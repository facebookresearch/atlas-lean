/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
public meta import CSLibExt.Computability.BusyBeaverOnesFive.KernelEval
public meta import CSLibExt.Computability.BusyBeaverOnesFive.Level4
public meta import CSLibExt.Computability.BusyBeaverOnesFive.FindLabels
public meta import CSLibExt.Computability.BusyBeaverOnesFive.FindTables
public meta import Lean
import all CSLibExt.Computability.BusyBeaverOnesFive.Level4
import all CSLibExt.Computability.BusyBeaverOnesFive.Cover
import all CSLibExt.Computability.BusyBeaverOnesFive.Split
import all CSLibExt.Computability.BusyBeaverOnesFive.Cells
import all CSLibExt.Computability.BusyBeaverOnesFive.Pipeline
import all CSLibExt.Computability.BusyBeaverOnesFive.Saturate
import all CSLibExt.Computability.BusyBeaverOnesFive.Search
import all CSLibExt.Computability.BusyBeaverOnesFive.LaneCheck
import all CSLibExt.Computability.BusyBeaverOnesFive.Labels
meta import all CSLibExt.Computability.BusyBeaverOnesFive.Level4
meta import all CSLibExt.Computability.BusyBeaverOnesFive.Search
meta import all CSLibExt.Computability.BusyBeaverOnesFive.FindLabels
meta import all CSLibExt.Computability.BusyBeaverOnesFive.FindTables

/-!
# Proofs for the parts of the search

The tactic `search_part` proves that a part of the search leads only to good machines. It finds the
tables that are left after the search, looks for a certificate for each of them, and states the
results as separate theorems, which the kernel checks.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

meta section

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.certify

open Lean Meta

/-- The columns of a list of tables that is given as one number (see `Hard.pack`). -/
def columns (x : Nat) : Nat × Array Nat :=
  let n := x &&& 0xFFFFFFFF
  (n, (Array.range 50).map fun j => (x >>> (32 + j * n)) &&& (1 <<< n - 1))

/-- The code of the table with number `i`. -/
def codeAt (cols : Array Nat) (i : Nat) : Nat := Id.run do
  let mut T := 0
  for k in [0:10] do
    let mut I := 0
    for p in [0:5] do
      if cols[10 * p + k]!.testBit i then I := I ||| (1 <<< p)
    T := T ||| (I <<< (10 * (k / 2 + 1) + 5 * (k % 2)))
  return T

/-- The columns that the search for labels uses, from those of `columns`. -/
def Columns.of (n : Nat) (cols : Array Nat) : Columns :=
  let one := 1 <<< n - 1
  let bit (p e : Nat) (b : Bool) : Nat :=
    if b then cols[10 * p + e]! else one ^^^ cols[10 * p + e]!
  { n := n
    w := cols.extract 0 10
    d := cols.extract 10 20
    undefined := (Array.range 10).map fun e => bit 2 e false &&& bit 3 e false &&& bit 4 e false
    next := (Array.range 50).map fun i =>
      let e := i / 5
      let c := i % 5 + 1
      bit 2 e (c.testBit 0) &&& bit 3 e (c.testBit 1) &&& bit 4 e (c.testBit 2) }

/-- The table with code `T` in the usual notation, one block for each state. -/
def text (T : Nat) : String :=
  "_".intercalate <| (List.range 5).map fun c => String.join <| (List.range 2).map fun a =>
    let I := instr T (c + 1) a
    if I < 4 then "---" else
      s!"{I &&& 1}{if I &&& 2 == 0 then "L" else "R"}{"0ABCDE".toList[I >>> 2]!}"

/-- The number of undefined instructions. -/
def gapCount (T : Nat) : Nat :=
  (List.range 10).countP fun e => instr T (e / 2 + 1) (e % 2) < 4

/-- A certificate for one table. -/
inductive Found where
  /-- labels for the cells -/
  | labels (l : Labels)
  /-- a certificate for this table only -/
  | single (e : Expr)
  /-- a statement about this table is given -/
  | known (e : Expr)
  /-- after `n` steps the instruction of the state `c` and the symbol `a` is not defined -/
  | split (n c a : Nat)
  | none

/-- Look for a certificate for the table with code `T`. -/
def find (known : List (Nat × Expr)) (T : Nat) : Found :=
  match known.lookup T with
  | some e => .known e
  | none =>
  match firstLabels? T easyKinds with
  | some l => .labels l
  | none =>
  let halts (s : Nat × Nat × Nat) : Found :=
    if gapCount T == 1 then .single (mkConst ``LaneCert.halt) else .split s.1 s.2.1 s.2.2
  match stop? T 3000 with
  | some s => halts s
  | none =>
  match firstLabels? T hardKinds with
  | some l => .labels l
  | none =>
  match stop? T 60000 with
  | some s => halts s
  | none =>
  let cycle (m : Bool) (c : Nat × Nat × Nat × Nat) : Found := .single <|
    mkApp5 (mkConst ``LaneCert.cycle) (mkConst (if m then ``Bool.true else ``Bool.false))
      (mkRawNatLit c.1) (mkRawNatLit c.2.1) (mkRawNatLit c.2.2.1) (mkRawNatLit c.2.2.2)
  match cycle? T 50000 false with
  | some c => cycle false c
  | none =>
  match cycle? T 50000 true with
  | some c => cycle true c
  | none => .none

/-- The list of the tables in which the instruction of the state `c` and the symbol `a` is defined
and all others are as in the table with code `T`, as one number (see `Hard.pack`). -/
def childTables (T c a : Nat) : Nat := Id.run do
  let mut x := 20
  for p in [0:5] do
    for k in [0:10] do
      let column := if k == 2 * (c - 1) + a
        then (List.range 20).foldl (fun s i => if (i + 4).testBit p then s ||| (1 <<< i) else s) 0
        else if (instr T (k / 2 + 1) (k % 2)).testBit p then 1 <<< 20 - 1 else 0
      x := x ||| (column <<< (32 + (10 * p + k) * 20))
  return x

/-- The numbers of the labels of side `s` that are in use, for the present numbers. -/
def Labels.numbers (l : Labels) (s : Nat) : Array Nat := Id.run do
  let mut c := 0
  let mut out := #[]
  for k in [0:if s == 0 then l.n0 else l.n1] do
    out := out.push c
    if l.sym[2 * k + s]! != 2 then c := c + 1
  return out

/-- Set the digits `(x * (w + 1) + num[k]) * n + i` of `acc` for all `k` in the set `m`. -/
partial def spread (num : Array Nat) (n i m p acc : Nat) : Nat :=
  if m == 0 then acc else
  let k := m.log2
  spread num n i (m ^^^ (1 <<< k)) p (acc ||| (1 <<< (p + num[k]! * n + i)))

/-- The labels of a group of machines on one side (see `Side`): symbols, the digits of the states,
blank labels, and the sets `succ` and `out`. -/
structure Rows where
  a : Array Nat
  succ : Nat
  out : Nat

/-- Add the labels of side `s` of machine `i` out of `n` machines with `w` labels. -/
def Rows.add (r : Rows) (n w i s : Nat) (l : Labels) (num other : Array Nat) : Rows := Id.run do
  let mut r := r
  for k in [0:if s == 0 then l.n0 else l.n1] do
    let x := 2 * k + s
    if l.sym[x]! != 2 then
      let j := num[k]!
      let c := l.st[x]!
      let bit := 1 <<< (j * n + i)
      if l.sym[x]! == 1 then r := { r with a := r.a.modify 0 (· ||| bit) }
      if c &&& 1 != 0 then r := { r with a := r.a.modify 1 (· ||| bit) }
      if c &&& 2 != 0 then r := { r with a := r.a.modify 2 (· ||| bit) }
      if c &&& 4 != 0 then r := { r with a := r.a.modify 3 (· ||| bit) }
      if k < l.blank then r := { r with a := r.a.modify 4 (· ||| bit) }
      let p := j * (w + 1) * n
      r := { r with
        succ := spread num n i l.succ[x]! p r.succ
        out := spread other n i l.out[x]! p r.out }
  return r

/-- A list literal. -/
def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- The term for one side of the labels of a group. -/
def Rows.toExpr (r : Rows) : Expr :=
  mkAppN (mkConst ``Side.mk) ((r.a.push r.succ).push r.out |>.map mkRawNatLit)

/-- State that the Boolean term `e` is true and let the kernel check it. -/
def checked (e : Expr) : MetaM Expr := do
  let type := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) e (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let name ← mkAuxDeclName `check
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- A proof that the machines in the set `mask` are covered by `w` labels for each side. -/
def labelledProof (h : Expr) (mask w : Nat) (L R : Rows) : MetaM (Expr × Expr) := do
  let m := mkRawNatLit mask
  let wE := mkRawNatLit w
  let l := L.toExpr
  let r := R.toExpr
  let k := mkLambda `h .default (mkConst ``Hard)
    (mkApp4 (mkConst ``Hard.labelled) (mkBVar 0) wE l r)
  let p ← checked (mkApp3 (mkConst ``Hard.keep) h m k)
  return (m, mkAppN (mkConst ``Hard.covers_of_labelled) #[h, m, wE, l, r, p])

/-- A proof that the machines of a group are covered. -/
def groupProof (h : Expr) (lanes : Array (Nat × Labels)) : MetaM (Expr × Expr) := do
  let n := lanes.size
  let w := lanes.foldl (fun w l => max w l.2.width) 0
  let mask := lanes.foldl (fun m l => m ||| (1 <<< l.1)) 0
  let mut L : Rows := ⟨#[0, 0, 0, 0, 0], 0, 0⟩
  let mut R := L
  for ((_, l), i) in lanes.zipIdx do
    let a := l.numbers 0
    let b := l.numbers 1
    L := L.add n w i 0 l a b
    R := R.add n w i 1 l b a
  labelledProof h mask w L R

/-- The largest number of machines in a group. -/
def groupSize : Nat := 512

/-- Proofs for the machines that are covered by the labels of `Sliced`, and the set of these
machines. -/
def slicedProofs (h : Expr) (n : Nat) (cols : Array Nat) :
    MetaM (Array (Expr × Expr) × Nat) := do
  let d := (Columns.of n cols).close
  let plan := gatherPlan n d.alive
  let get := gather d.alive plan
  let lanes := (Array.range n).filter d.alive.testBit
  let digits (p : Nat) := (Array.range 10).map fun e => get cols[10 * p + e]!
  let sym := digits 0
  let st := #[digits 2, digits 3, digits 4]
  let succ := d.succ.map get
  let out := d.out.map get
  let mut proofs := #[]
  for j in [0:(lanes.size + groupSize - 1) / groupSize] do
    let lo := groupSize * j
    let m := min groupSize (lanes.size - lo)
    let part (x : Nat) : Nat := (x >>> lo) &&& (1 <<< m - 1)
    let one := 1 <<< m - 1
    let row (first : Nat) (xs : Array Nat) : Nat :=
      (Array.range 10).foldl (fun acc e => acc ||| (part xs[e]! <<< ((e + 1) * m))) first
    let set (xs : Array Nat) (s : Nat) : Nat := (Array.range 121).foldl (fun acc i =>
      acc ||| (part xs[2 * i + s]! <<< ((i / 11 * 12 + i % 11) * m))) 0
    let side (s : Nat) : Rows :=
      ⟨#[row 0 sym, row one st[0]!, row 0 st[1]!, row 0 st[2]!, one], set succ s, set out s⟩
    let mask := d.alive &&& ((1 <<< (lanes[lo + m - 1]! + 1)) - (1 <<< lanes[lo]!))
    proofs := proofs.push (← labelledProof h mask 11 (side 0) (side 1))
  return (proofs, d.alive)

/-- The largest widths of the groups. -/
def widths : List Nat := [8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384]

/-- A proof that all tables of the list `Hard.unpack x` are good. The list `known` contains proofs
that all machines that follow a table are good. -/
partial def goodProof (known : List (Nat × Expr)) (x : Nat) : MetaM Expr := do
  let xE := mkRawNatLit x
  let h := mkApp (mkConst ``Hard.unpack) xE
  let (n, cols) := columns x
  let (sliced, done) ← slicedProofs h n cols
  let mut proofs := sliced
  let mut groups : Array (Array (Nat × Labels)) := Array.replicate widths.length #[]
  let mut single : Array Expr := #[]
  let mut missing := #[]
  let laneCert := mkConst ``LaneCert
  for i in [0:n] do
    if done.testBit i then continue
    let T := codeAt cols i
    let TE := mkRawNatLit T
    let iE := mkRawNatLit i
    let isKnown (e : Expr) : MetaM (Expr × Expr) := do
      let p ← checked (mkApp2 (mkConst ``Nat.beq)
        (mkApp2 (mkConst ``laneCode) (mkApp (mkConst ``Hard.t) h) iE) TE)
      return (mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit 1) iE,
        mkApp5 (mkConst ``Hard.covers_of_known) h iE TE e p)
    match find known T with
    | .labels l =>
      let w := l.width
      match widths.findIdx? (w ≤ ·) with
      | some g =>
        groups := groups.modify g (·.push (i, l))
        if groups[g]!.size == groupSize then
          proofs := proofs.push (← groupProof h groups[g]!)
          groups := groups.set! g #[]
      | none => missing := missing.push T
    | .single e =>
      single := single.push (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat)
        laneCert iE e)
    | .known e => proofs := proofs.push (← isKnown e)
    | .split n c a =>
      let y := childTables T c a
      let h' := mkApp (mkConst ``Hard.unpack) (mkRawNatLit y)
      let args := #[TE, mkRawNatLit n, mkRawNatLit n,
        mkConst (#[``St.a, ``St.b, ``St.c, ``St.d, ``St.e][c - 1]!),
        mkConst (if a == 0 then ``Bool.false else ``Bool.true), h']
      let p ← checked (mkAppN (mkConst ``splitCheck) args)
      let q ← goodProof known y
      proofs := proofs.push (← isKnown (mkAppN (mkConst ``known_of_split) (args ++ #[p, q])))
    | .none => missing := missing.push T
  if !missing.isEmpty then
    throwError "no certificate for {missing.toList.map fun T => (T, text T)}"
  if !single.isEmpty then
    let list := listE (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) laneCert)
      single.toList
    let p ← checked (mkApp2 (mkConst ``Hard.singles) h list)
    proofs := proofs.push (mkApp (mkConst ``maskOf) list,
      mkApp3 (mkConst ``Hard.covers_of_singles) h list p)
  for g in groups do
    if !g.isEmpty then proofs := proofs.push (← groupProof h g)
  if proofs.isEmpty then throwError "no tables"
  let (m, p) := proofs.toList.tail.foldl (fun (m, p) (m', p') =>
    (mkApp2 (mkConst ``Nat.lor) m m', mkApp5 (mkConst ``Hard.Covers.lor) h m m' p p')) proofs[0]!
  let one := mkApp (mkConst ``full) (mkApp (mkConst ``Hard.n) h)
  let c ← checked (mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.land) one m) one)
  return mkApp4 (mkConst ``Hard.Covers.good) h m p c

/-- The number of a literal. -/
def natLit (e : Expr) : MetaM Nat := do
  let some n ← (evalNat e).run | throwError "{e} is no literal"
  return n

/-- The tables `T` with a hypothesis `Known T`. -/
def knownTables : MetaM (List (Nat × Expr)) := do
  let mut known := []
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Known 1 then known := (← natLit t.appArg!, d.toExpr) :: known
  return known

/-- Prove a goal `(Hard.unpack x).Good` for a literal `x`. Hypotheses `Known T` are used for the
tables `T`. -/
elab "good_tables" : tactic => Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Hard.Good 1 && t.appArg!.isAppOfArity ``Hard.unpack 1 do
    throwError "good_tables: the goal is not `(Hard.unpack x).Good`"
  g.assign (← goodProof (← knownTables) (← natLit t.appArg!.appArg!))
  return []

/-- The list with the table `T` only, as one number (see `Hard.pack`). -/
def oneTable (T : Nat) : Nat :=
  (List.range 50).foldl (init := 1) fun x j =>
    if (instr T (j % 10 / 2 + 1) (j % 2)).testBit (j / 10) then x ||| (1 <<< (32 + j)) else x

/-- Prove a goal `Known T` with a large system of labels. -/
elab "wide_labels" : tactic => Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Known 1 do throwError "wide_labels: the goal is not `Known T`"
  let T ← natLit t.appArg!
  let some l := firstLabels? T wideKinds | throwError "wide_labels: no labels for {text T}"
  let h := mkApp (mkConst ``Hard.unpack) (mkRawNatLit (oneTable T))
  let (_, p) ← groupProof h #[(0, l)]
  let q ← checked (mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``laneCode) (mkApp (mkConst ``Hard.t) h) (mkRawNatLit 0)) (mkRawNatLit T))
  g.assign (mkApp4 (mkConst ``known_of_covers) h (mkRawNatLit T) q p)
  return []

/-- The tables that are left in the part with `n` machines from number `a` on, as one number. -/
def partTables (a n : Nat) : MetaM Nat := do
  let some (.defnInfo level4) := (← getEnv).find? ``level4 | throwError "no batch"
  let x ← natLit level4.value.appArg!
  return (Machines.ofBatch x a n).search (levelsHigh.map (·.map fun g => (g.p, g.r, g.sieve)))

/-- A proof of `Part a n`. -/
def partProof (known : List (Nat × Expr)) (a n : Nat) : MetaM Expr := do
  let hard := mkConst ``Hard
  let aE := mkRawNatLit a
  let nE := mkRawNatLit n
  let x ← partTables a n
  let xE := mkRawNatLit x
  let test := mkLambda `h .default hard (← withLocalDeclD `h hard fun h => do
    let e ← mkAppM ``Eq #[h, mkApp (mkConst ``Hard.unpack) xE]
    return (← mkDecide e).abstract #[h])
  let p ← checked (mkApp3 (mkConst ``searchPart) aE nE test)
  return mkApp5 (mkConst ``part_of_searchPart) aE nE xE p (← goodProof known x)

/-- Prove a goal `Part a n` for literals `a` and `n`. Hypotheses `Known T` are used for the
tables `T`. -/
elab "search_part" : tactic => Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Part 2 do throwError "search_part: the goal is not a part"
  g.assign (← partProof (← knownTables) (← natLit t.getAppArgs[0]!) (← natLit t.getAppArgs[1]!))
  return []

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.certify
