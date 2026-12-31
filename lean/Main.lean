import Tits.Check

/-! Replay certificates written by `tits certify`:
`lake env lean --run Main.lean FILE...` -/
open Tits

abbrev Toks := StateT (List String) (Except String)

def tok : Toks String := do
  match ← get with
  | [] => throw "unexpected end of certificate"
  | t :: ts => set ts; return t
def nat : Toks Nat := do
  let t ← tok
  match t.toNat? with
  | some n => return n
  | none => throw s!"expected a number, found '{t}'"

section
variable (tbl : Array Name) (N : ℕ)
def name : Toks Name := do
  let i ← nat
  match tbl[i]? with
  | some n => return n
  | none => throw s!"unknown name {i}"
def phase : Toks (Phase N) := do
  let r ← nat
  let u ← nat
  if h : u.Coprime N then return ⟨(r : ZMod N), ZMod.unitOfCoprime u h⟩
  else throw s!"{u} is not a unit modulo {N}"
def cell (kind : String) : Toks Cell := do
  match kind with
  | "zero" => return .zero (← name tbl)
  | "pair" => return .tri true (← name tbl) (← name tbl) (← name tbl)
  | "fork" => return .tri false (← name tbl) (← name tbl) (← name tbl)
  | k => throw s!"unknown item '{k}'"
/-- Items up to the closing keyword. -/
partial def items (stop : String) (acc : List (Item (Phase N))) : Toks (List (Item (Phase N))) := do
  let k ← tok
  if k == stop then return acc
  match k with
  | "wire" => items stop (Tits.wire (← name tbl) (← name tbl) (← phase N) :: acc)
  | "loop" => items stop (Tits.loop (← phase N) :: acc)
  | _ => items stop (.cell (← cell tbl k) :: acc)
partial def acts (acc : List (Act (Phase N))) : Toks (List (Act (Phase N))) := do
  match ← tok with
  | "final" => return acc.reverse
  | "fuse" => acts (.fuse (← name tbl) (← name tbl) (← name tbl) (← phase N) (← phase N) :: acc)
  | "meet" =>
    let A ← cell tbl (← tok)
    let B ← cell tbl (← tok)
    acts (.meet A B (← phase N) :: acc)
  | k => throw s!"unknown step '{k}'"
end

partial def table (tbl : Array Name) : Toks (Array Name) := do
  match ← tok with
  | "init" => return tbl
  | "port" => table (tbl.push (.port (← nat) (← nat)))
  | "new" =>
    let p ← name tbl
    let q ← name tbl
    let k ← nat
    if h : k < 8 then table (tbl.push (.new p q ⟨k, h⟩)) else throw "bad port index"
  | k => throw s!"unknown name kind '{k}'"

def certificate : Toks (Except String Nat) := do
  unless (← tok) == "tits-certificate" do throw "not a Tits certificate"
  unless (← nat) == 1 do throw "unsupported certificate version"
  match ← nat with
  | 0 => throw "level must be positive"
  | n + 1 =>
    let tbl ← table #[]
    let s ← items tbl (n + 1) "steps" []
    let as ← acts tbl (n + 1) []
    let t ← items tbl (n + 1) "end" []
    unless (← get).isEmpty do throw "trailing input"
    if check (s : Net (Phase (n + 1))) as t then return .ok as.length
    else return .error "the steps do not reduce the initial net to a normal form equal to the final net"

def checkFile (path : String) : IO UInt32 := do
  let ws := (← IO.FS.readFile path).split Char.isWhitespace |>.toList.map (·.toString) |>.filter (· ≠ "")
  match certificate.run ws with
  | .error e => IO.eprintln s!"{path}: malformed: {e}"; return 2
  | .ok (.error e, _) => IO.eprintln s!"{path}: rejected: {e}"; return 1
  | .ok (.ok n, _) =>
    IO.println s!"{path}: verified, unique normal form, every reduction to it takes {n} steps"
    return 0

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "usage: lake env lean --run Main.lean FILE..."; return 2
  let mut worst := 0
  for path in args do worst := max worst (← checkFile path)
  return worst
