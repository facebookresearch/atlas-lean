/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PackedMemoryArray
public import Mathlib.Data.Nat.Log

/-!
# Updates and access traces of packed memory arrays

The fixed-size relation `PackedMemoryArray.IsInsertion` counts the incoming element in the
ancestor tests. Here a full leaf triggers a search and redistribution **before** the insertion.
Deletion tests densities **after** removal. A resize copies into a disjoint array, incorporating
that update. The caller supplies the location; no key search is charged to the array.

The source specifies even spacing, scans and a constant-factor rebuild rule, not integer rounding,
word-by-word traces or the treatment of tiny populations. We use equal segment lengths and place
rank `t` at offset `⌊t w / k⌋` for `k` elements in `w` slots. Removing an element from a leaf is
implemented by writing back the remaining leaf contents evenly, not by accumulating holes at the
removed positions. This choice matters for short scans within a leaf. When a full leaf's contents
move, the insertion position travels with the order, not with the old physical leaf number.

One slot is one word. A counting scan reads slots, and a redistribution compacts from the left
then spreads from the right, so a write cannot overwrite an unread element. Counts, scan cursors
and the element being inserted are register state. There is no stored tree or auxiliary array of
positions. `Work` counts transfers of individual elements into slots (including intermediate and
same-slot writes) and charges one for a removal. It also records all slot addresses, gaps included.

## References

* [M. A. Bender, E. D. Demaine and M. Farach-Colton, *Cache-Oblivious B-Trees*
  (§2.3, pp. 8–10 of the authors' copy)][bender2005cacheoblivious].
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.PackedMemoryArray

/-- Parameters independent of the cache. At a build with `n` elements use `2 ^ height n` segments
of `width n` words. The factor is relative to the population at the last build. Populations up to
`cutoff` use direct copying. These size functions and the cutoff are implementation choices.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, pp. 8–9)][bender2005cacheoblivious]. -/
structure Scheme where
  /-- The three fixed endpoint densities, with leaf upper bound one. -/
  thresholds : Thresholds
  /-- Growth or shrinkage factor triggering a rebuild. -/
  factor : ℝ
  /-- Rebuilding requires a genuine change of scale outside the small case. -/
  one_lt_factor : 1 < factor
  /-- Upper limit of the small case. -/
  cutoff : ℕ
  /-- Length of one segment at a build. -/
  width : ℕ → ℕ
  /-- Height of the implicit tree at a build. -/
  height : ℕ → ℕ

/-- A variable-size packed memory array with a base word address and the population `epoch` at
its last build. Its dimensions are those chosen then, not functions of today's population.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]. -/
structure State (α : Type*) [ord : LinearOrder α] (P : Scheme) where
  /-- Address of slot zero. -/
  base : ℕ
  /-- Population at the last build. -/
  epoch : ℕ
  /-- Sorted storage with gaps. -/
  data : PackedMemoryArray α (P.width epoch) (P.height epoch)

/-- An update by key. Equal keys are allowed; deletion removes one occurrence. -/
inductive Update (α : Type*) where
  /-- Insert a key. -/
  | insert (x : α)
  /-- Remove a present key. -/
  | delete (x : α)

/-- Element writes and removals, and the word addresses read or written, in order. -/
structure Work where
  /-- Number of element placements and removals. -/
  moves : ℕ
  /-- Word access trace. -/
  accesses : List ℕ
  deriving DecidableEq

/-- Execute two pieces of work in order, adding moves and concatenating traces. -/
def Work.followedBy (u v : Work) : Work :=
  ⟨u.moves + v.moves, u.accesses ++ v.accesses⟩

variable {α : Type*} [ord : LinearOrder α] {s h : ℕ} {P : Scheme}

/-- Contents of the window at depth `d`, index `i`, gaps included. List slicing clips to the
array if the index is out of range. -/
def cells (A : PackedMemoryArray α s h) (d i : ℕ) : List (Option α) :=
  let w := capacity s h d
  ((List.ofFn A.slot).drop (i * w)).take w

/-- The supplied segment `j` fits the insertion in sorted order or contains the key to delete.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]. -/
def Located (A : PackedMemoryArray α s h) (op : Update α) (j : ℕ) : Prop :=
  match op with
  | .insert x => A.IsSegmentOf x j
  | .delete x => j < 2 ^ h ∧ x ∈ (A.cells h j).reduceOption

/-- Even distribution with a fixed rounding convention: in a window of `w` slots containing `k`
elements, each offset `⌊t w / k⌋` for `0 ≤ t < k` is occupied. There are no offsets to check
when `k = 0`. The discrepancy condition is `EvenlySpread`.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious] for even redistribution; rounding is a convention here. -/
def Spaced (A : PackedMemoryArray α s h) (d i : ℕ) : Prop :=
  let w := capacity s h d
  let k := A.count d i
  A.EvenlySpread d i k ∧ ∀ t < k, A.occupancy {i * w + t * w / k} = 1

/-- A freshly built array has the current population as its reference and spreads all its
elements over the root window. -/
def State.Fresh (A : State α P) : Prop :=
  A.epoch = A.data.elements.length ∧ A.data.Spaced 0 0

/-- The nearest strict ancestor of segment `j` within both inclusive thresholds. Test the
counts in `A` itself: the old array on insertion, the array after leaf removal on deletion.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]. -/
def FirstAncestor (T : Thresholds) (A : PackedMemoryArray α s h) (j d : ℕ) : Prop :=
  d < h ∧ WithinThresholds T s h d (A.count d (ancestor h d j)) ∧
    ∀ e, d < e → e < h → ¬ WithinThresholds T s h e (A.count e (ancestor h e j))

/-- Read a window at `src` left to right and write each encountered element to the next position
in a dense prefix at `dst`. The prefix length is the number of elements already seen. Reversing
this trace reads the dense prefix backwards and writes the indicated layout, including its gaps.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious] for scans; we fix the two-cursor implementation. -/
def packTrace (src dst : ℕ) (xs : List (Option α)) : List ℕ :=
  xs.zipIdx.flatMap fun (x, i) =>
    if x.isSome then [src + i, dst + (xs.take i).reduceOption.length] else [src + i]

/-- Compact `xs` into the beginning of the destination and spread backwards into `ys`, charging
one placement for every element on each pass. The calling relation checks the contents agree. -/
def copyWork (src dst : ℕ) (xs ys : List (Option α)) : Work :=
  ⟨xs.reduceOption.length + ys.reduceOption.length,
    packTrace src dst xs ++ (packTrace dst dst ys).reverse⟩

/-- Redistribute an ordered sequence from `xs` to `ys` with the indicated update, or unchanged
for `none`. On insertion reserve a gap in the output and write the new element last. On deletion
clear its input slot first. The other elements must match in order, not just in number.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious] for the operations; we fix the traces and charges. -/
def Redistribute (src dst : ℕ) (xs ys : List (Option α)) (op : Option (Update α))
    (u : Work) : Prop :=
  match op with
  | none => xs.reduceOption = ys.reduceOption ∧ u = copyWork src dst xs ys
  | some (.insert x) => ∃ i, ys[i]? = some (some x) ∧
      xs.reduceOption = (ys.set i none).reduceOption ∧
      u = (copyWork src dst xs (ys.set i none)).followedBy ⟨1, [dst + i]⟩
  | some (.delete x) => ∃ i, xs[i]? = some (some x) ∧
      (xs.set i none).reduceOption = ys.reduceOption ∧
      u = Work.followedBy ⟨1, [src + i]⟩ (copyWork src dst (xs.set i none) ys)

/-- Rewrite just one window at depth `d`, index `i`, of the array at `base`, leaving all other
slots untouched. The result in the window is evenly spaced, also for a leaf edit.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]; we implement leaf removal with even spacing. -/
def Rewrite (base : ℕ) (A B : PackedMemoryArray α s h) (d i : ℕ) (op : Option (Update α))
    (u : Work) : Prop :=
  let start := base + i * capacity s h d
  (∀ p : Fin (s * 2 ^ h), (p : ℕ) ∉ window s h d i → B.slot p = A.slot p) ∧
    B.Spaced d i ∧ Redistribute start start (A.cells d i) (B.cells d i) op u

/-- Counting scans after reading segment `j`: on the way to depth `d`, read each new sibling
window outwards, right to left for a left sibling and left to right for a right sibling. No
moves, no accesses to tree nodes and no rereading nested windows.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]. -/
def climb (base s h j d : ℕ) : Work :=
  ⟨0, (List.range (h - d)).flatMap fun r =>
    let i := ancestor h (h - r) j
    let w := capacity s h (h - r)
    if i % 2 = 0 then List.range' (base + (i + 1) * w) w
    else (List.range' (base + (i - 1) * w) w).reverse⟩

/-- Local insertion after identifying and reading leaf `j`. Use the leaf if it has room. If it
is full, spread the first acceptable strict ancestor without the new key, scan the resulting
window for the key's new leaf `l`, then insert there. The two redistributions are charged
separately, even if a key moves in both.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]. -/
def InsertAt (T : Thresholds) (base : ℕ) (A : PackedMemoryArray α s h) (x : α) (j : ℕ)
    (B : PackedMemoryArray α s h) (u : Work) : Prop :=
  (A.count h j < s ∧ Rewrite base A B h j (some (.insert x)) u) ∨
    (A.count h j = s ∧ ∃ d D l v z, FirstAncestor T A j d ∧
      let i := ancestor h d j
      let w := capacity s h d
      Rewrite base A D d i none v ∧ D.IsSegmentOf x l ∧ ancestor h d l = i ∧
        D.count h l < s ∧ Rewrite base D B h l (some (.insert x)) z ∧
        u = (((climb base s h j d).followedBy v).followedBy
          ⟨0, List.range' (base + i * w) w⟩).followedBy z)

/-- Local deletion after identifying and reading leaf `j`. Remove one occurrence from the leaf;
stop if its new count passes the density test. Otherwise scan outwards and spread the nearest
strict ancestor passing the test in the array **after** removal.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious]. -/
def DeleteAt (T : Thresholds) (base : ℕ) (A : PackedMemoryArray α s h) (x : α) (j : ℕ)
    (B : PackedMemoryArray α s h) (u : Work) : Prop :=
  ∃ D v, Rewrite base A D h j (some (.delete x)) v ∧
    ((WithinThresholds T s h h (D.count h j) ∧ B = D ∧ u = v) ∨
      (¬ WithinThresholds T s h h (D.count h j) ∧ ∃ d z, FirstAncestor T D j d ∧
        Rewrite base D B d (ancestor h d j) none z ∧
        u = (v.followedBy (climb base s h j d)).followedBy z))

/-- Rebuild if the new count `n` reaches the growth or shrinkage factor from `epoch`, or if
either count is small. The comparison includes equality; the factor is real.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, p. 9)][bender2005cacheoblivious] for rebuilding; we specify the small case. -/
def Scheme.Rebuild (P : Scheme) (epoch n : ℕ) : Prop :=
  epoch ≤ P.cutoff ∨ n ≤ P.cutoff ∨ P.factor * epoch ≤ n ∨ P.factor * n ≤ epoch

/-- One update at a known segment. At a rebuild, scan the old array and incorporate the edit in
a copy to disjoint freshly sized storage. Otherwise read the segment and perform the local
procedure at the same base and dimensions. The initial counting scan and every copy are charged.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, pp. 8–9)][bender2005cacheoblivious]. -/
def Step (A : State α P) (op : Update α) (j : ℕ) (B : State α P) (u : Work) : Prop :=
  let n := A.data.elements.length
  let resize := P.Rebuild A.epoch (match op with | .insert _ => n + 1 | .delete _ => n - 1)
  let s := P.width A.epoch
  let h := P.height A.epoch
  Located A.data op j ∧
    ((resize ∧ B.Fresh ∧
      (A.base + s * 2 ^ h ≤ B.base ∨ B.base + P.width B.epoch * 2 ^ P.height B.epoch ≤ A.base) ∧
      ∃ v, Redistribute A.base B.base (A.data.cells 0 0) (B.data.cells 0 0) (some op) v ∧
        u = Work.followedBy ⟨0, List.range' A.base (s * 2 ^ h)⟩ v) ∨
    (¬ resize ∧ ∃ D v, B = ⟨A.base, A.epoch, D⟩ ∧
      (match op with
       | .insert x => InsertAt P.thresholds A.base A.data x j D v
       | .delete x => DeleteAt P.thresholds A.base A.data x j D v) ∧
      u = Work.followedBy ⟨0, List.range' (A.base + j * s) s⟩ v))

/-- Finite update histories starting at any fresh build, indexed by the final state, operations
in order, total work and the sum of `⌊log₂(N + 2)⌋²` over pre-update populations `N`. Initial
construction is not an update. No bound on any cost is a premise of this relation.

Source: [Bender, Demaine and Farach-Colton, *Cache-Oblivious B-Trees*
(§2.3, pp. 9–10)][bender2005cacheoblivious] for amortization; the history indices and
small-size convention are specified here. -/
inductive Run : State α P → List (Update α) → Work → ℕ → Prop where
  /-- Before the first update. -/
  | start {A : State α P} (fresh : A.Fresh) : Run A [] ⟨0, []⟩ 0
  /-- Append a legal update, charging it at the current population. -/
  | next {A B : State α P} {ops : List (Update α)} {u v : Work} {q j : ℕ} {op : Update α}
      (past : Run A ops u q) (step : Step A op j B v) :
      Run B (ops ++ [op]) (u.followedBy v) (q + Nat.log 2 (A.data.elements.length + 2) ^ 2)

end Cslib.Algorithms.Lean.PackedMemoryArray
