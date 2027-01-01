/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import Lean
public meta import Std.Data.HashMap

/-!
# Finding labels

Compiled code that finds the labels of `Labels` for one machine while the files are elaborated.
Nothing about this code needs a proof: the kernel checks all labels it finds.

A label is a function of the cells on one side of the head that is computed from the far end:
writing a cell in front of cells with a known label gives a new label. Three kinds of labels are
used. *Windows* keep the last instructions that wrote each of the nearest cells. *Words* split
the cells into words of a fixed length and count equal neighbouring words. *Automata* read all
cells, in addition to a window.
-/

meta section

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.certify

/-- The way in which labels are made. -/
inductive Kind where
  /-- windows of `m + 1` cells, each with the last `k` instructions, without repetitions if
  `distinct` -/
  | win (k : Nat) (distinct : Bool) (m : Nat)
  /-- words of length `len`, counted up to `c`, and from there on modulo `p` -/
  | words (len c p : Nat)
  /-- windows and the state of an automaton, which goes from the state `s` to `a[2 * s + b]` when it
  reads the symbol `b` -/
  | auto (a : Array Nat) (k : Nat) (distinct : Bool) (m : Nat)

/-- The instruction of the machine with code `T` for the state `c` (from 1) and the symbol `x`. -/
@[inline] def instr (T c x : Nat) : Nat := (T >>> (10 * c + 5 * x)) &&& 31

/-- The last `k` instructions of a cell after the instruction `e`, without repetitions. -/
partial def distinctHist (e x pos out : Nat) : Nat :=
  if x == 0 then out else
  let y := x &&& 15
  if y == e then distinctHist e (x >>> 4) pos out
  else distinctHist e (x >>> 4) (pos + 4) (out + (y <<< pos))

/-- The content of a cell after instruction number `e` wrote `w` on a cell with content `c`. -/
def newCell (k : Nat) (distinct : Bool) (e w c : Nat) : Nat :=
  if k == 0 then w else
  let h := c >>> 1
  let h := if distinct then distinctHist e h 4 e else e + (h <<< 4)
  w + 2 * (h &&& ((1 <<< (4 * k)) - 1))

/-- Labels of a machine, both sides together: the label with number `i` on side `s` (`0` is left)
has the index `2 * i + s`. The rows `succ`, `out` and `inn` are sets of numbers of labels; `inn` are
the labels on the other side that have this label in `out`. -/
structure Labels where
  ids : Std.HashMap Nat Nat
  code : Array Nat
  sym : Array Nat
  st : Array Nat
  succ : Array Nat
  out : Array Nat
  inn : Array Nat
  /-- the number of labels on both sides -/
  n0 : Nat
  n1 : Nat
  /-- the number of labels for the blank tape, which come first -/
  blank : Nat

/-- The index of the label with the given code on side `s`; new labels are added. -/
@[inline] def Labels.index (l : Labels) (s code sym st : Nat) : Nat × Labels :=
  match l.ids[2 * code + s]? with
  | some i => (i, l)
  | none =>
    let i := if s == 0 then 2 * l.n0 else 2 * l.n1 + 1
    let l := if l.code.size ≤ i then
        { l with code := (l.code.push 0).push 0, sym := (l.sym.push 0).push 0
                 st := (l.st.push 0).push 0, succ := (l.succ.push 0).push 0
                 out := (l.out.push 0).push 0, inn := (l.inn.push 0).push 0 }
      else l
    (i, { l with
      ids := l.ids.insert (2 * code + s) i
      code := l.code.set! i code
      sym := l.sym.set! i sym
      st := l.st.set! i st
      n0 := if s == 0 then l.n0 + 1 else l.n0
      n1 := if s == 0 then l.n1 else l.n1 + 1 })

/-- Put the pairs of the label `x` and the labels of the set `m` on the list of open pairs. A pair
of a label with index `x` and a label with number `k` on the other side is `x + 2 ^ 20 * k`. -/
partial def pushAll (x m : Nat) (q : Array Nat) : Array Nat :=
  if m == 0 then q else
  let k := m.log2
  pushAll x (m ^^^ (1 <<< k)) (q.push (x + (k <<< 20)))

/-- Put the pairs of the labels of the set `m` on side `s` and the label with number `k` on the
other side on the list of open pairs. -/
partial def pushAll' (s k m : Nat) (q : Array Nat) : Array Nat :=
  if m == 0 then q else
  let x := m.log2
  pushAll' s k (m ^^^ (1 <<< x)) (q.push (2 * x + s + (k <<< 20)))

/-- Note in `inn` that the labels of the set `m` on side `s` follow the label with number `x`. -/
partial def noteAll (s x m : Nat) (inn : Array Nat) : Array Nat :=
  if m == 0 then inn else
  let k := m.log2
  noteAll s x (m ^^^ (1 <<< k)) (inn.modify (2 * k + s) (· ||| (1 <<< x)))

/-- Add the labels of the set `m` to the scanned cells after the label with index `y`. -/
@[inline] def addOut (y m : Nat) (l : Labels) (q : Array Nat) : Labels × Array Nat :=
  let old := l.out[y]!
  let new := m ^^^ (m &&& old)
  if new == 0 then (l, q) else
    ({ l with out := l.out.set! y (old ||| new), inn := noteAll (1 - y % 2) (y / 2) new l.inn },
      pushAll y new q)

/-- Add the labels of the set `m` to the labels after the label with index `y`. -/
@[inline] def addSucc (y m : Nat) (l : Labels) (q : Array Nat) : Labels × Array Nat :=
  let old := l.succ[y]!
  let new := m ^^^ (m &&& old)
  if new == 0 then (l, q) else
    ({ l with succ := l.succ.set! y (old ||| new) }, pushAll' (1 - y % 2) (y / 2) l.inn[y]! q)

/-- Close the labels under the steps of the machine with code `T`. A label holds the contents of
the cells, `cell` bits for each cell and the nearest cell first, and the state. -/
partial def closeWin (T k : Nat) (distinct : Bool) (cell rest cap : Nat) (l : Labels)
    (q : Array Nat) : Option Labels :=
  if h : q.size = 0 then some l else
  let p := q[q.size - 1]
  let q := q.pop
  let x := p &&& 0xFFFFF
  let t := x % 2
  let s := 1 - t
  let y := 2 * (p >>> 20) + s
  let c := l.st[x]!
  let a := l.sym[y]!
  let i := instr T c a
  if i < 4 then none else
  if l.n0 > cap || l.n1 > cap then none else
  let w := i &&& 1
  let n := i >>> 2
  let cy := l.code[y]!
  let e := newCell k distinct (2 * c + a - 1) w (cy &&& (1 <<< cell - 1))
  let after := l.succ[y]!
  if (i >>> 1) &&& 1 == s then
    -- the new cell goes to side `t`
    let (z, l) := l.index t (e + (((l.code[x]! &&& (1 <<< rest - 1)) + (n <<< rest)) <<< cell)) w n
    let (l, q) := addSucc z (1 <<< (x / 2)) l q
    let (l, q) := addOut z after l q
    closeWin T k distinct cell rest cap l q
  else
    let (z, l) :=
      l.index s (e + ((((cy >>> cell) &&& (1 <<< rest - 1)) + (n <<< rest)) <<< cell)) w n
    let (l, q) := addSucc z after l q
    let (l, q) := addOut z (1 <<< (x / 2)) l q
    closeWin T k distinct cell rest cap l q

/-- Labels that are windows. -/
def windows (T k : Nat) (distinct : Bool) (m cap : Nat) : Option Labels :=
  closeWin T k distinct (4 * k + 1) ((4 * k + 1) * m) cap
    { ids := (({} : Std.HashMap Nat Nat).insert 0 0).insert 1 1
      code := #[0, 0], sym := #[0, 0], st := #[1, 1], succ := #[1, 1], out := #[1, 0]
      inn := #[0, 1], n0 := 1, n1 := 1, blank := 1 } #[0]

/-- The label for a cell with symbol `w`, written on entering state `n`, in front of the cells with
the label `z`: words of length `len`, counted up to `c` and then modulo `p`. A label holds the state
(3 bits), the number of cells in front of the first complete word (4 bits), these cells (nearest
cell first), and the words with their counts (3 bits), nearest word first. -/
def pushWord (len c p w n z : Nat) : Nat :=
  let u := (z >>> 3) &&& 15
  let part := w + 2 * ((z >>> 7) &&& (1 <<< len - 1))
  let words := z >>> (7 + len)
  if u + 1 < len then n + ((u + 1) <<< 3) + ((part + (words <<< len)) <<< 7) else
  let b := words &&& (1 <<< (len + 3) - 1)
  let count := b >>> len
  if count == 0 && part == 0 then n
  else if count != 0 && (b &&& (1 <<< len - 1)) == part then
    let count := if count + 1 < c + p then count + 1 else c
    n + ((words - b + part + (count <<< len)) <<< (7 + len))
  else n + (((words <<< (len + 3)) + part + (1 <<< len)) <<< (7 + len))

/-- The label for a cell with symbol `w` and content `e`, written on entering state `n`, in front of
the cells with the label `z`. With an automaton a label holds its state (4 bits) and a window. -/
def Kind.push (kind : Kind) (e w n z : Nat) : Nat :=
  match kind with
  | .words len c p => pushWord len c p w n z
  | .win .. => 0
  | .auto a k _ m =>
    let cell := 4 * k + 1
    a[2 * (z &&& 15) + w]! + ((e + ((((z >>> 4) &&& (1 <<< (cell * m) - 1)) + (n <<< (cell * m)))
      <<< cell)) <<< 4)

/-- The content of the first cell of the label `y` after instruction number `i` wrote `w` there. -/
def Kind.cell (kind : Kind) (i w y : Nat) : Nat :=
  match kind with
  | .auto _ k distinct _ => newCell k distinct i w ((y >>> 4) &&& (1 <<< (4 * k + 1) - 1))
  | _ => w

mutual

/-- Close the labels under the steps of the machine with code `T`. -/
partial def close (T : Nat) (kind : Kind) (cap : Nat) (l : Labels) (q : Array Nat) :
    Option Labels :=
  if h : q.size = 0 then some l else
  let p := q[q.size - 1]
  let q := q.pop
  let x := p &&& 0xFFFFF
  let t := x % 2
  let s := 1 - t
  let y := 2 * (p >>> 20) + s
  let c := l.st[x]!
  let a := l.sym[y]!
  let i := instr T c a
  if i < 4 then none else
  if l.n0 > cap || l.n1 > cap then none else
  let w := i &&& 1
  let n := i >>> 2
  let e := kind.cell (2 * c + a - 1) w l.code[y]!
  let after := l.succ[y]!
  if (i >>> 1) &&& 1 == s then
    let (z, l) := l.index t (kind.push e w n l.code[x]!) w n
    let (l, q) := addSucc z (1 <<< (x / 2)) l q
    let (l, q) := addOut z after l q
    close T kind cap l q
  else closeBack T kind cap e w n s (1 <<< (x / 2)) after l q

/-- The new cell stays on the side `s` of the scanned cell, in front of the labels of `after`. -/
partial def closeBack (T : Nat) (kind : Kind) (cap e w n s x after : Nat) (l : Labels)
    (q : Array Nat) : Option Labels :=
  if after == 0 then close T kind cap l q else
  let k := after.log2
  let (z, l) := l.index s (kind.push e w n l.code[2 * k + s]!) w n
  let (l, q) := addSucc z (1 <<< k) l q
  let (l, q) := addOut z x l q
  closeBack T kind cap e w n s x (after ^^^ (1 <<< k)) l q

end

/-- The labels of the given kind for the machine with code `T`, if there are at most `cap` on each
side and no undefined instruction is reached. -/
def labels? (T : Nat) (kind : Kind) (cap : Nat) : Option Labels :=
  match kind with
  | .win k distinct m => windows T k distinct m cap
  | .words len .. =>
    let codes := (Array.range (2 * len)).map fun i => 1 + 8 * (i / 2)
    let ids := (Array.range (2 * len)).foldl (fun m i => m.insert (2 * codes[i]! + i % 2) i)
      ({} : Std.HashMap Nat Nat)
    close T kind cap
      { ids := ids, code := codes, sym := Array.replicate (2 * len) 0
        st := Array.replicate (2 * len) 1
        succ := (Array.range (2 * len)).map fun i => 1 <<< ((i / 2 + len - 1) % len)
        out := (Array.replicate (2 * len) 0).set! 0 1, inn := (Array.replicate (2 * len) 0).set! 1 1
        n0 := len, n1 := len, blank := len } #[0]
  | .auto .. => close T kind cap
    { ids := (({} : Std.HashMap Nat Nat).insert 0 0).insert 1 1
      code := #[0, 0], sym := #[0, 0], st := #[1, 1], succ := #[1, 1], out := #[1, 0]
      inn := #[0, 1], n0 := 1, n1 := 1, blank := 1 } #[0]

/-! ### Fewer labels -/

/-- The union of the rows `rows` of the labels in the set `m` on side `s` whose set in `test`
contains `x`. -/
partial def unionOf (s x : Nat) (test rows : Array Nat) (m acc : Nat) : Nat :=
  if m == 0 then acc else
  let k := m.log2
  let i := 2 * k + s
  unionOf s x test rows (m ^^^ (1 <<< k))
    (if test[i]!.testBit x then acc ||| rows[i]! else acc)

/-- The labels that may come after a scanned cell with symbol `a` when the label with number `x`
on side `t` was written last; `cand` gives the labels for each side, state and symbol. -/
def goodAfter (T : Nat) (l : Labels) (cand : Array Nat) (t x a : Nat) : Nat :=
  let i := instr T l.st[2 * x + t]! a
  let s := 1 - t
  if (i >>> 1) &&& 1 == s then unionOf t x l.succ l.out cand[2 * ((i &&& 1) + 2 * (i >>> 2)) + t]! 0
  else unionOf s x l.out l.succ cand[2 * ((i &&& 1) + 2 * (i >>> 2)) + s]! 0

/-- The sets `goodAfter` of all labels on side `t`: the one for the label with number `x` and the
symbol `a` has the index `2 * x + a`. -/
def goodSets (T : Nat) (l : Labels) (cand : Array Nat) (t : Nat) : Array Nat :=
  (Array.range (2 * if t == 0 then l.n0 else l.n1)).map fun k =>
    if l.sym[2 * (k / 2) + t]! == 2 then 0 else goodAfter T l cand t (k / 2) (k % 2)

/-- Whether the labels in `m` can follow a scanned cell with symbol `a` after each label of `xs`. -/
partial def allGood (good : Array Nat) (a m xs : Nat) : Bool :=
  if xs == 0 then true else
  let x := xs.log2
  if m &&& good[2 * x + a]! == m then allGood good a m (xs ^^^ (1 <<< x)) else false

/-- Replace `j` by `i` in the sets of `rows` at the indices `d * k + s` for the numbers `k` in `ks`,
which all contain `j`. -/
partial def rename (i j d s ks : Nat) (rows : Array Nat) : Array Nat :=
  if ks == 0 then rows else
  let k := ks.log2
  rename i j d s (ks ^^^ (1 <<< k))
    (rows.modify (d * k + s) fun r => (r ^^^ (1 <<< j)) ||| (1 <<< i))

/-- Unite the entries `a` and `b` of `rows`. -/
@[inline] def join (a b : Nat) (rows : Array Nat) : Array Nat :=
  rows.set! a (rows[a]! ||| rows[b]!) |>.set! b 0

/-- For each number `x` the set of the `k` such that `x` is in the set `rows[2 * k + s]`. -/
def transpose (n s : Nat) (rows : Array Nat) : Array Nat := Id.run do
  let mut out := Array.replicate n 0
  for k in [0:rows.size / 2] do
    let mut m := rows[2 * k + s]!
    while m != 0 do
      let x := m.log2
      m := m ^^^ (1 <<< x)
      out := out.modify x (· ||| (1 <<< k))
  return out

/-- Labels while those of one side are united: `good` are the sets `goodAfter` for the labels of the
other side, separated by the scanned symbol, `pred` tells for each label which labels have it in
`succ`, and `goodOf` in which sets of `good` it is. -/
structure Uniting where
  l : Labels
  good : Array Nat
  pred : Array Nat
  goodOf0 : Array Nat
  goodOf1 : Array Nat

/-- Unite the labels `i` and `j` of side `s` if the result is closed. -/
def Uniting.unite (u : Uniting) (s i j : Nat) : Uniting :=
  let ⟨l, good, pred, goodOf0, goodOf1⟩ := u
  let a := 2 * i + s
  let b := 2 * j + s
  let ia := l.inn[a]!
  let ib := l.inn[b]!
  let sa := l.succ[a]!
  let sb := l.succ[b]!
  let c := l.sym[a]!
  let both := sa &&& sb
  let common := ia &&& ib
  if allGood good c (sb ^^^ both) (ia ^^^ common) &&
      allGood good c (sa ^^^ both) (ib ^^^ common) then
    let t := 1 - s
    let succ := join a b (rename i j 2 s pred[j]! l.succ)
    let inn := join a b (rename i j 2 t l.out[b]! l.inn)
    let out := join a b (rename i j 2 t ib l.out)
    ⟨{ l with succ := succ, out := out, inn := inn, sym := l.sym.set! b 2 },
      rename i j 2 1 goodOf1[j]! (rename i j 2 0 goodOf0[j]! good),
      join i j (rename i j 1 0 sb pred), join i j goodOf0, join i j goodOf1⟩
  else ⟨l, good, pred, goodOf0, goodOf1⟩

/-- Try to unite the label `i` with those of the list. -/
def Uniting.with (u : Uniting) (s i : Nat) : List Nat → Uniting
  | [] => u
  | j :: js => (if u.l.sym[2 * j + s]! == 2 then u else u.unite s i j).with s i js

/-- Unite the labels of the list as far as possible. -/
def Uniting.all (u : Uniting) (s : Nat) : List Nat → Uniting
  | [] => u
  | i :: is => (if u.l.sym[2 * i + s]! == 2 then u else u.with s i is).all s is

/-- The elements of a set, in front of the list `out`. -/
partial def elements (m : Nat) (out : List Nat) : List Nat :=
  if m == 0 then out else
  let k := m.log2
  elements (m ^^^ (1 <<< k)) (k :: out)

/-- The labels for each side, state and symbol. -/
def candidates (l : Labels) : Array Nat := Id.run do
  let mut cand := Array.replicate 24 0
  for k in [0:l.n0] do
    if l.sym[2 * k]! != 2 then
      cand := cand.modify (2 * (l.sym[2 * k]! + 2 * l.st[2 * k]!)) (· ||| (1 <<< k))
  for k in [0:l.n1] do
    if l.sym[2 * k + 1]! != 2 then
      cand := cand.modify (2 * (l.sym[2 * k + 1]! + 2 * l.st[2 * k + 1]!) + 1) (· ||| (1 <<< k))
  return cand

/-- Unite the labels of side `s` as far as possible. -/
def Labels.reduceSide (T s : Nat) (l : Labels) : Labels := Id.run do
  let cand := candidates l
  let n := if s == 0 then l.n0 else l.n1
  let good := goodSets T l cand (1 - s)
  let mut u : Uniting := ⟨l, good, transpose n s l.succ, transpose n 0 good, transpose n 1 good⟩
  for k in [2:12] do
    u := u.all s (elements cand[2 * k + s]! [])
  return u.l

/-- Unite labels as far as possible. -/
def Labels.reduce (T : Nat) (l : Labels) : Labels :=
  let l := (l.reduceSide T 0).reduceSide T 1
  if l.n0 + l.n1 > 160 then (l.reduceSide T 0).reduceSide T 1 else l

/-- The number of labels that are left on side `s`. -/
def Labels.size (l : Labels) (s : Nat) : Nat := Id.run do
  let mut c := 0
  for k in [0:if s == 0 then l.n0 else l.n1] do
    if l.sym[2 * k + s]! != 2 then c := c + 1
  return c

/-! ### The search -/

/-- The larger number of labels on a side. -/
def Labels.width (l : Labels) : Nat := max (l.size 0) (l.size 1)

/-- The automaton that counts the ones modulo `p`, starting with the first one. -/
def countOnes (p : Nat) : Array Nat := (Array.range (2 * p + 2)).map fun i =>
  let s := i / 2
  if s == 0 then i else if i % 2 == 1 then s % p + 1 else s

/-- The automaton that counts the cells modulo `p`, starting with the first one. -/
def countCells (p : Nat) : Array Nat := (Array.range (2 * p + 2)).map fun i =>
  let s := i / 2
  if s == 0 then i else s % p + 1

/-- The automaton that counts the last equal cells modulo `p`. -/
def countRun (p : Nat) : Array Nat := (Array.range (4 * p + 2)).map fun i =>
  let s := i / 2
  if s == 0 then i
  else if s ≤ p then if i % 2 == 1 then s % p + 1 else p + 1
  else if i % 2 == 1 then 1 else (s - p) % p + p + 1

/-- The kinds of labels that are tried first, each with the largest number of labels. -/
def easyKinds : List (Kind × Nat) :=
  [(.win 2 true 0, 24), (.auto (countCells 2) 0 false 1, 24), (.win 2 true 1, 24),
    (.win 4 false 0, 32), (.win 4 false 1, 48), (.win 6 false 1, 64)]

/-- The kinds of labels for the other machines. -/
def hardKinds : List (Kind × Nat) :=
  [(.auto (countOnes 2) 0 false 2, 48), (.win 3 true 1, 96), (.win 8 false 1, 96),
    (.win 11 false 1, 128), (.words 1 1 2, 24), (.win 4 true 2, 128), (.win 14 false 1, 160),
    (.win 8 false 1, 200), (.win 16 false 1, 200), (.win 4 false 0, 160), (.win 14 false 1, 300),
    (.auto (countOnes 3) 2 true 1, 160), (.words 2 1 2, 200), (.words 1 3 3, 96),
    (.win 5 true 1, 300), (.win 0 false 14, 300), (.win 16 false 1, 400), (.words 1 2 2, 96),
    (.win 8 false 0, 400), (.auto (countRun 2) 3 true 1, 200), (.win 7 true 3, 600),
    (.win 1 false 14, 600), (.words 4 2 1, 600), (.win 16 false 1, 600), (.words 2 2 3, 300),
    (.win 11 false 1, 600), (.words 3 1 1, 128), (.win 5 false 0, 400), (.win 5 false 2, 400),
    (.words 8 1 1, 600), (.auto (countRun 3) 3 true 1, 64), (.words 2 3 1, 600),
    (.words 4 2 3, 600), (.win 2 false 10, 600), (.win 9 true 2, 300), (.words 2 3 5, 600),
    (.auto (countCells 2) 2 true 0, 24), (.words 1 3 2, 160), (.words 7 1 1, 300),
    (.words 2 1 3, 600), (.words 4 3 1, 600)]

/-- Kinds of labels for a few machines that need many labels. -/
def wideKinds : List (Kind × Nat) :=
  [(.auto #[0, 1, 2, 3, 1, 3, 2, 1] 0 false 0, 24), (.win 23 false 0, 320), (.win 2 false 16, 320),
    (.win 0 false 17, 420), (.win 9 true 3, 460), (.win 14 false 2, 500), (.win 16 false 3, 540),
    (.win 14 false 1, 660), (.win 35 false 1, 700), (.win 21 false 1, 760)]

/-- The labels of the first kind in the list that works, united if there are many. -/
def firstLabels? (T : Nat) : List (Kind × Nat) → Option Labels
  | [] => none
  | (kind, cap) :: ks =>
    match labels? T kind cap with
    | some l => some (if l.n0 ≤ 16 && l.n1 ≤ 16 then l else l.reduce T)
    | none => firstLabels? T ks

/-- The number of steps after which the machine with code `T` reaches an undefined instruction, if
there are at most `fuel` of them, the number of the state and the scanned symbol. -/
def stop? (T fuel : Nat) : Option (Nat × Nat × Nat) := Id.run do
  let mut c := 1
  let mut a := 0
  let mut l := 0
  let mut r := 0
  for t in [0:fuel] do
    let i := instr T c a
    if i < 4 then return some (t, c, a)
    if i &&& 2 != 0 then
      l := 2 * l + (i &&& 1)
      a := r &&& 1
      r := r >>> 1
    else
      r := 2 * r + (i &&& 1)
      a := l &&& 1
      l := l >>> 1
    c := i >>> 2
  return none

/-- Look for a cycle that `cycleCheck` accepts, for the mirror image if `m` holds: two times at
which the head is not left of a cell that was visited before, with the same state, scanned cell and
cells on the left as far as they are visited in between. -/
def cycle? (T fuel : Nat) (m : Bool) : Option (Nat × Nat × Nat × Nat) := Id.run do
  let start := fuel + 4
  let mut tape : Array Nat := Array.replicate (2 * start) 0
  let mut p := start
  let mut c := 1
  let mut hi := p
  -- the lowest position from the first time on, and before
  let mut low := p
  let mut before := p
  -- the first time: its number, state, scanned cell, position, and the cells on the left
  let mut first : Option (Nat × Nat × Nat × Nat × Array Nat) := none
  let mut next := 1
  for t in [0:fuel] do
    let a := tape[p]!
    if p ≥ hi then
      if let some (t₁, c₁, a₁, p₁, left) := first then
        if c == c₁ && a == a₁ && p ≥ p₁ then
          let j := p₁ - low
          if (List.range j).all fun i => tape[p - 1 - i]! == left.getD i 0 then
            return some (max (start - before) (j + start - p₁), t₁, j, t - t₁ - 1)
      if t ≥ next then
        before := min before low
        first := some (t, c, a, p, tape.extract before p |>.reverse)
        low := p
        next := 2 * next + 1
    let i := instr T c a
    if i < 4 then return none
    tape := tape.set! p (i &&& 1)
    p := if (i &&& 2 != 0) != m then p + 1 else p - 1
    c := i >>> 2
    if p > hi then hi := p
    if p < low then low := p
  return none

/-! ### Many machines at once -/

/-- The sets `succ` and `out` for a fixed list of labels and many machines: the entry with number
`2 * (11 * x + k) + s` is the set of machines for which the label `k` is in the set of the label `x`
on side `s`. The label `0` stands for blank cells, and the label `e + 1` for a cell that was written
by instruction number `e`. -/
structure Sliced where
  /-- the machines for which no undefined instruction was found -/
  alive : Nat
  succ : Array Nat
  out : Array Nat
  /-- pairs of labels that have to be looked at -/
  todo : Array Nat

/-- The index of a set in the arrays of `Sliced`. -/
@[inline] def slot (s x k : Nat) : Nat := 2 * (11 * x + k) + s

/-- Add `k` to the set `succ` of the label `x` on side `s` for the machines in `m`. -/
def Sliced.addSucc (d : Sliced) (s x k m : Nat) : Sliced := Id.run do
  let i := slot s x k
  let old := d.succ[i]!
  let new := m ^^^ (m &&& old)
  if new == 0 then return d
  let mut todo := d.todo
  for y in [0:11] do
    let u := new &&& d.out[slot (1 - s) y x]!
    if u != 0 then todo := todo.modify (slot (1 - s) y x) (· ||| u)
  return { d with succ := d.succ.set! i (old ||| new), todo := todo }

/-- Add `k` to the set `out` of the label `x` on side `s` for the machines in `m`. -/
def Sliced.addOut (d : Sliced) (s x k m : Nat) : Sliced :=
  let i := slot s x k
  let old := d.out[i]!
  let new := m ^^^ (m &&& old)
  if new == 0 then d else
    { d with out := d.out.set! i (old ||| new), todo := d.todo.modify i (· ||| new) }

/-- The columns of a list of tables: written symbols, movements to the right, undefined
instructions, and the next states. -/
structure Columns where
  n : Nat
  w : Array Nat
  d : Array Nat
  undefined : Array Nat
  /-- the entry `5 * e + c` is the set of machines that go to the state `c` after instruction `e` -/
  next : Array Nat

/-- Look at the pair of the label `x` on side `t` and the label `k` of the scanned cell for the
machines in `m`. -/
def Sliced.visit (d : Sliced) (cols : Columns) (t x k m : Nat) : Sliced := Id.run do
  let s := 1 - t
  let mut d := d
  let one := m &&& (if k == 0 then 0 else cols.w[k - 1]!)
  for c in [0:5] do
    let st := if x == 0 then (if c == 0 then m else 0) else m &&& cols.next[5 * (x - 1) + c]!
    if st != 0 then
      for a in [0:2] do
        let g := if a == 1 then st &&& one else st ^^^ (st &&& one)
        if g != 0 then
          let e := 2 * c + a
          let bad := g &&& cols.undefined[e]!
          if bad != 0 then d := { d with alive := d.alive ^^^ (d.alive &&& bad) }
          let g := g ^^^ bad
          let right := g &&& cols.d[e]!
          let into := if s == 1 then right else g ^^^ right
          let back := g ^^^ into
          if into != 0 then
            d := d.addSucc t (e + 1) x into
            for j in [0:11] do
              let u := into &&& d.succ[slot s k j]!
              if u != 0 then d := d.addOut t (e + 1) j u
          if back != 0 then
            for j in [0:11] do
              let u := back &&& d.succ[slot s k j]!
              if u != 0 then d := d.addSucc s (e + 1) j u
            d := d.addOut s (e + 1) x back
  return d

/-- Close the labels for all machines. -/
def Columns.close (cols : Columns) : Sliced := Id.run do
  let zero := Array.replicate 242 0
  let one := 1 <<< cols.n - 1
  let mut d : Sliced := ⟨one, zero.set! 0 one |>.set! 1 one, zero.set! 0 one, zero.set! 0 one⟩
  let mut changed := true
  while changed do
    changed := false
    for i in [0:242] do
      let m := d.todo[i]! &&& d.alive
      if m != 0 then
        d := { d with todo := d.todo.set! i 0 }
        d := d.visit cols (i % 2) (i / 22) (i / 2 % 11) m
        changed := true
  return d

/-- The stages that move the digits in `m` to the front, for numbers of `n` digits. -/
def gatherPlan (n m : Nat) : Array (Nat × Nat) := Id.run do
  let one := 1 <<< n - 1
  let mut plan := #[]
  let mut m := m
  let mut holes := ((one ^^^ m) <<< 1) &&& one
  let mut s := 1
  while s < n do
    -- the parity of the number of holes up to each digit
    let mut p := holes
    let mut k := 1
    while k < n do
      p := (p ^^^ (p <<< k)) &&& one
      k := 2 * k
    let move := p &&& m
    plan := plan.push (s, move)
    m := (m ^^^ move) ||| (move >>> s)
    holes := holes ^^^ (holes &&& p)
    s := 2 * s
  return plan

/-- Move the digits of `x` in `m` to the front. -/
def gather (m : Nat) (plan : Array (Nat × Nat)) (x : Nat) : Nat :=
  plan.foldl (fun x (s, move) => let t := x &&& move; (x ^^^ t) ||| (t >>> s)) (x &&& m)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.certify
