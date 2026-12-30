/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Std.Data.HashMap.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Heap comparisons in bounded-depth Even–Shiloach trees

Each vertex maintains a tournament heap on its distinct original neighbors. Its leaves
have fixed addresses, including after an edge disappears. An internal node caches the
winning key and vertex. A repair follows one address and compares once at each fork
on the way back up. An empty heap is represented by a single vacant leaf.

The cost counts comparisons of keys, including vacant slots, in the tournament heaps.
Reading adjacency lists (which may have repetitions), indexing, and the schedule of
examinations are separate costs. Correctness of a query only depends on current levels,
even during propagation when those levels can differ from shortest distances.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EvenShiloach

@[expose] public section

/-- The operations on the neighbor heaps are undirected deletion, a level increase
to the specified new level, and a request for a minimum-level live neighbor. -/
inductive HeapEvent (V : Type) where
  | delete (u v : V)
  | raise (u : V) (level : ℕ)
  | query (v : V)

namespace Heap

variable {V : Type}

/-- A heap node stores a level and vertex together, or `none` for a vacancy. -/
abbrev Entry (V : Type) := Option (ℕ × V)

/-- An occupied entry ranks at its level and a vacancy ranks at `D + 2`. -/
def rank (D : ℕ) (x : Entry V) : ℕ :=
  match x with
  | none => D + 2
  | some (k, _) => k

/-- A perfect binary tree indexed by height, with an entry at each leaf and fork. -/
inductive Tree (V : Type) : ℕ → Type where
  | leaf (x : Entry V) : Tree V 0
  | fork {d : ℕ} (x : Entry V) (left right : Tree V d) : Tree V (d + 1)

variable {d : ℕ}

/-- The entry stored at the top of a tree, including when the tree is a single leaf. -/
def root : Tree V d → Entry V
  | .leaf x => x
  | .fork x _ _ => x

/-- Combine two trees of equal height under a fork that stores the lower-ranked
root entry, choosing the left entry on ties. -/
def join (D : ℕ) (l r : Tree V d) : Tree V (d + 1) :=
  .fork (if rank D (root l) ≤ rank D (root r) then root l else root r) l r

/-- Build a tree of height `h` from `f 0` through `f (2 ^ h - 1)` in order.
Return the tree and the number of rank comparisons, one per join. -/
def build (D : ℕ) : (h : ℕ) → (ℕ → Entry V) → Tree V h × ℕ
  | 0, f => (.leaf (f 0), 0)
  | h + 1, f =>
    let l := build D h f
    let r := build D h (fun j => f (2 ^ h + j))
    (join D l.1 r.1, l.2 + r.2 + 1)

/-- Replace the leaf at zero-based index `i`, using the last leaf if `i` is out of range.
Recompute the entries on the path back to the root and count one comparison per fork. -/
def repair (D : ℕ) : {h : ℕ} → Tree V h → ℕ → Entry V → Tree V h × ℕ
  | 0, .leaf _, _, x => (.leaf x, 0)
  | h + 1, .fork _ l r, i, x =>
    if i < 2 ^ h then
      let p := repair D l i x
      (join D p.1 r, p.2 + 1)
    else
      let p := repair D r (i - 2 ^ h) x
      (join D l p.1, p.2 + 1)

end Heap

end

namespace Heap

variable {V : Type} {d : ℕ} (D : ℕ)

private theorem build_cost (d : ℕ) (f : ℕ → Entry V) :
    (build D d f).2 + 1 = 2 ^ d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [build, pow_succ]
    have hl := ih f
    have hr := ih (fun j => f (2 ^ d + j))
    omega

private theorem repair_cost (t : Tree V d) (i : ℕ) (x : Entry V) :
    (repair D t i x).2 = d := by
  induction t generalizing i with
  | leaf => rfl
  | @fork d _ l r il ir =>
    simp only [repair]
    split <;> simp only [il, ir]

private theorem build_congr (d : ℕ) {f g : ℕ → Entry V}
    (h : ∀ j < 2 ^ d, f j = g j) : (build D d f).1 = (build D d g).1 := by
  induction d generalizing f g with
  | zero => simp [build, h 0]
  | succ d ih =>
    rw [pow_succ] at h
    simp only [build]
    exact congrArg₂ (join D) (ih fun j hj => h j (by omega))
      (ih fun j hj => h (2 ^ d + j) (by omega))

-- Agreement with rebuilding is an invariant. The implementation calls only
-- repair on a key change and retains the untouched subtree.
private theorem repair_build (d i : ℕ) {f g : ℕ → Entry V} (hi : i < 2 ^ d)
    (h : ∀ j, j ≠ i → f j = g j) :
    (repair D (build D d f).1 i (g i)).1 = (build D d g).1 := by
  induction d generalizing f g i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | succ d ih =>
    rw [pow_succ] at hi
    simp only [build, join, repair]
    split
    · change join D _ _ = join D _ _
      apply congrArg₂ (join D)
      · exact ih i (by omega) h
      · exact build_congr D d (fun j _ => h (2 ^ d + j) (by omega))
    · change join D _ _ = join D _ _
      apply congrArg₂ (join D)
      · exact build_congr D d (fun j hj => h j (by omega))
      · have e := ih (i - 2 ^ d) (f := fun j => f (2 ^ d + j))
          (g := fun j => g (2 ^ d + j)) (by omega) (fun j hj => h _ (by omega))
        rwa [Nat.add_sub_of_le (by omega : 2 ^ d ≤ i)] at e

private theorem root_spec (d : ℕ) (f : ℕ → Entry V) :
    let x := root (build D d f).1
    (∃ i < 2 ^ d, x = f i) ∧ ∀ i < 2 ^ d, rank D x ≤ rank D (f i) := by
  induction d generalizing f with
  | zero =>
    refine ⟨⟨0, by decide, rfl⟩, fun i hi => ?_⟩
    have : i = 0 := by simpa using hi
    subst i
    exact le_rfl
  | succ d ih =>
    obtain ⟨⟨i, hi, ei⟩, hl⟩ := ih f
    obtain ⟨⟨j, hj, ej⟩, hr⟩ := ih (fun j => f (2 ^ d + j))
    have rj (l r : Tree V d) : root (join D l r) =
        if rank D (root l) ≤ rank D (root r) then root l else root r := rfl
    simp only [build, rj, pow_succ]
    by_cases h : rank D (root (build D d f).1) ≤
        rank D (root (build D d (fun j => f (2 ^ d + j))).1)
    · simp only [ite_eq_left h]
      refine ⟨⟨i, by omega, ei⟩, fun k hk => ?_⟩
      by_cases e : k < 2 ^ d
      · exact hl k e
      · simpa [Nat.add_sub_of_le (le_of_not_gt e)] using h.trans (hr (k - 2 ^ d) (by omega))
    · simp only [ite_eq_right h]
      refine ⟨⟨2 ^ d + j, by omega, ej⟩, fun k hk => ?_⟩
      by_cases e : k < 2 ^ d
      · exact (le_of_not_ge h).trans (hl k e)
      · simpa [Nat.add_sub_of_le (le_of_not_gt e)] using hr (k - 2 ^ d) (by omega)

end Heap

variable {n : ℕ}

@[expose] public section

namespace Heap

/-- The current list of live neighbors and the current level of each vertex in `Fin n`. -/
structure State (n : ℕ) where
  live : Fin n → List (Fin n)
  level : Fin n → ℕ

/-- Start with each adjacency list deduplicated and the supplied levels. -/
def start (G : DirectedAdjacency (Fin n)) (initial : Fin n → ℕ) : State n :=
  ⟨fun v => (G.adjacency v).dedup, initial⟩

/-- A deletion of `(a, b)` requires `b` to be live at `a`. A raise must strictly
increase the level to at most `D + 1`. Every query is legal. -/
def legal (D : ℕ) (q : State n) : HeapEvent (Fin n) → Prop
  | .delete a b => b ∈ q.live a
  | .raise u k => q.level u < k ∧ k ≤ D + 1
  | .query _ => True

/-- Apply an event without checking legality. A deletion removes the edge in both
directions, a raise sets the specified level, and a query leaves the state unchanged. -/
def step (q : State n) : HeapEvent (Fin n) → State n
  | .delete a b => { q with live := fun v =>
      if v = a then (q.live v).filter (· != b)
      else if v = b then (q.live v).filter (· != a) else q.live v }
  | .raise u k => { q with level := Function.update q.level u k }
  | .query _ => q

/-- Each event is legal in the state reached from `q` by applying all preceding events. -/
def valid (D : ℕ) (q : State n) : List (HeapEvent (Fin n)) → Prop
  | [] => True
  | e :: es => legal D q e ∧ valid D (step q e) es

/-- The deduplicated adjacency list of `v` in the original graph, in heap slot order. -/
def slots (G : DirectedAdjacency (Fin n)) (v : Fin n) := (G.adjacency v).dedup

/-- For `d` distinct original neighbors of `v`, the heap height is zero if `d = 0`
and `⌊log₂ d⌋ + 1` otherwise. -/
def height (G : DirectedAdjacency (Fin n)) (v : Fin n) : ℕ :=
  let d := (slots G v).length
  if d = 0 then 0 else Nat.log 2 d + 1

/-- One tree per vertex, with its height determined by the original neighbor count. -/
abbrev Forest (G : DirectedAdjacency (Fin n)) :=
  (v : Fin n) → Tree (Fin n) (height G v)

/-- Collect the first components of `p v` into a dependent function on `Fin m`
and sum the second components over all indices. -/
def collect : {m : ℕ} → {β : Fin m → Type} → ((v : Fin m) → β v × ℕ) →
    ((v : Fin m) → β v) × ℕ
  | 0, _, _ => (fun i => Fin.elim0 i, 0)
  | m + 1, β, p =>
    let a := p 0
    let r := collect (m := m) (β := fun i => β i.succ) (fun i => p i.succ)
    (Fin.cons a.1 r.1, a.2 + r.2)

/-- The vertices to notify are both endpoints of a deletion, the live neighbors
of a vertex whose level rises, or no vertices for a query. -/
def affected (q : State n) : HeapEvent (Fin n) → List (Fin n)
  | .delete a b => [a, b]
  | .raise u _ => q.live u
  | .query _ => []

/-- Replace `t v` by the tree from `p v` at each listed vertex, leaving other trees
unchanged. Sum the comparison counts from `p` once per list occurrence. -/
def applyAt (G : DirectedAdjacency (Fin n)) (t : Forest G)
    (p : (v : Fin n) → Tree (Fin n) (height G v) × ℕ) :
    List (Fin n) → Forest G × ℕ
  | [] => (t, 0)
  | v :: vs =>
    let a := p v
    let r := applyAt G t p vs
    (Function.update r.1 v a.1, a.2 + r.2)

/-- A table of positions that locates each original neighbor `u` of `v` in `slots G v`.
Positions for non-neighbors are unrestricted. -/
structure Index (G : DirectedAdjacency (Fin n)) where
  pos : Fin n → Fin n → ℕ
  lookup : ∀ v u, u ∈ slots G v → (slots G v)[pos v u]? = some u

/-- Build a hash table for each vertex mapping original neighbors to their zero-based
slot positions, with zero as the default for non-neighbors. -/
def index (G : DirectedAdjacency (Fin n)) : Index G :=
  let table := Vector.ofFn (fun v => Std.HashMap.ofList (slots G v).zipIdx)
  { pos := fun v u => table[v.val].getD u 0
    lookup := by
      intro v u hu
      have hn : ((slots G v).zipIdx.map Prod.fst).Nodup := by
        rw [List.zipIdx_map_fst]
        exact List.nodup_dedup _
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn
      have hm : (u, (slots G v).idxOf u) ∈ (slots G v).zipIdx := by
        apply List.mem_iff_getElem?.mpr
        exact ⟨(slots G v).idxOf u, by simp [List.getElem?_idxOf hu]⟩
      have hp : (Std.HashMap.ofList (slots G v).zipIdx).getD u 0 = (slots G v).idxOf u :=
        Std.HashMap.getD_ofList_of_mem
          (by simp) (hn.imp fun h => by simpa using h) hm
      simp only [table, Vector.getElem_ofFn, Fin.eta, hp, List.getElem?_idxOf hu] }

/-- For a deletion of `(a, b)`, clear the slot indexed by `b` if `v = a` and by `a`
otherwise. For a raise of `u`, write its new level and vertex into the slot indexed by `u`.
Return the updated heap and repair comparison count. A query returns the original heap
and zero comparisons. -/
def notify (G : DirectedAdjacency (Fin n)) (I : Index G) (D : ℕ)
    (e : HeapEvent (Fin n)) (t : Forest G) (v : Fin n) :
    Tree (Fin n) (height G v) × ℕ :=
  match e with
  | .delete a b => repair D (t v) (I.pos v (if v = a then b else a)) none
  | .raise u k => repair D (t v) (I.pos v u) (some (k, u))
  | .query _ => (t v, 0)

/-- A reported level paired with an optional vertex in `Fin n`. -/
abbrev Answer (n : ℕ) := ℕ × Option (Fin n)

/-- Report an occupied entry's level and vertex, or `(D + 1, none)` for a vacancy. -/
def answer (D : ℕ) : Entry (Fin n) → Answer n
  | none => (D + 1, none)
  | some (k, u) => (k, some u)

/-- The reported level is at most `D + 1` and at most every live neighbor's level.
A reported vertex must be a live neighbor of `v` attaining that level. An absent vertex
requires an empty neighborhood and level `D + 1`. -/
def minimumAt (D : ℕ) (q : State n) (v : Fin n) (x : Answer n) : Prop :=
  x.1 ≤ D + 1 ∧ (∀ u ∈ q.live v, x.1 ≤ q.level u) ∧
    match x.2 with
    | none => x.1 = D + 1 ∧ q.live v = []
    | some u => u ∈ q.live v ∧ x.1 = q.level u

/-- The answers correspond in order to exactly the queries, each satisfying `minimumAt`
in the state reached from `q` by the preceding events. -/
def correct (D : ℕ) (q : State n) : List (HeapEvent (Fin n)) → List (Answer n) → Prop
  | [], xs => xs = []
  | .query v :: es, xs =>
    ∃ x ys, xs = x :: ys ∧ minimumAt D q v x ∧ correct D q es ys
  | e :: es, xs => correct D (step q e) es xs

/-- Run the events from the given state and forest. Read query answers from heap roots
and update the affected heaps on deletions and raises. Return the answers in order and
the total number of repair comparisons. -/
def process (G : DirectedAdjacency (Fin n)) (I : Index G) (D : ℕ) (q : State n)
    (t : Forest G) : List (HeapEvent (Fin n)) → List (Answer n) × ℕ
  | [] => ([], 0)
  | .query v :: es =>
    let r := process G I D q t es
    (answer D (root (t v)) :: r.1, r.2)
  | e :: es =>
    let p := applyAt G t (notify G I D e t) (affected q e)
    let r := process G I D (step q e) p.1 es
    (r.1, p.2 + r.2)

/-- Build the neighbor heaps for the supplied initial levels and run the operations.
Return the list of query answers and the number of heap comparisons. Each vacant
slot ranks above level `D + 1`. -/
def execute (G : DirectedAdjacency (Fin n)) (D : ℕ) (initial : Fin n → ℕ)
    (ops : List (HeapEvent (Fin n))) : List (Answer n) × ℕ :=
  let q := start G initial
  let p := collect (β := fun v => Tree (Fin n) (height G v))
    (fun v =>
      let a := (slots G v).toArray
      build D (height G v) (fun i => a[i]?.map (fun u => (initial u, u))))
  let r := process G (index G) D q p.1 ops
  (r.1, p.2 + r.2)

end Heap

/-- Initially all edges of the graph are live. A deletion must remove a live edge and
removes it in both directions. A raise must strictly increase a level to at most
`D + 1`. Queries are unrestricted. -/
def ValidHeapEvents (G : DirectedAdjacency (Fin n)) (D : ℕ) (initial : Fin n → ℕ)
    (ops : List (HeapEvent (Fin n))) : Prop :=
  Heap.valid D (Heap.start G initial) ops

/-- Output of constructing one tournament heap per vertex and processing `ops` from
`initial`. Every response and the comparison total are fixed by this computation. -/
structure HeapRun (G : DirectedAdjacency (Fin n)) (D : ℕ) (initial : Fin n → ℕ)
    (ops : List (HeapEvent (Fin n))) where
  answers : List (Heap.Answer n)
  comparisons : ℕ
  execution : Heap.execute G D initial ops = (answers, comparisons)

/-- Exactly one answer per query, in order. An answer gives the minimum current level
at most `D + 1` and a live vertex attaining it, or `(D + 1, none)` for an empty
neighborhood. A live neighbor at level `D + 1` is still eligible. -/
def HeapRun.answersCorrect {G : DirectedAdjacency (Fin n)} {D : ℕ} {initial : Fin n → ℕ}
    {ops : List (HeapEvent (Fin n))} (r : HeapRun G D initial ops) : Prop :=
  Heap.correct D (Heap.start G initial) ops r.answers

end

namespace Heap

variable {G : DirectedAdjacency (Fin n)} {D : ℕ} {q : State n}

-- At most one handle in a given heap is touched by a single event.
private def target (q : State n) (v : Fin n) : HeapEvent (Fin n) → Option (Fin n)
  | .delete a b => if v = a then some b else if v = b then some a else none
  | .raise u _ => if v ∈ q.live u then some u else none
  | .query _ => none

private def entry (q : State n) (v u : Fin n) : Entry (Fin n) :=
  if u ∈ q.live v then some (q.level u, u) else none

private def contents (G : DirectedAdjacency (Fin n)) (q : State n) (v : Fin n) (i : ℕ) :
    Entry (Fin n) :=
  (slots G v)[i]?.bind (entry q v)

private structure Sound (G : DirectedAdjacency (Fin n)) (D : ℕ) (q : State n) : Prop where
  sub : ∀ v, ∀ ⦃u⦄, u ∈ q.live v → u ∈ (G.adjacency v).toFinset
  nodup : ∀ v, (q.live v).Nodup
  symm : ∀ u v, u ∈ q.live v → v ∈ q.live u
  loopless : ∀ v, v ∉ q.live v
  bound : ∀ v, q.level v ≤ D + 1

private theorem Sound.advance {e : HeapEvent (Fin n)} (h : Sound G D q) (he : legal D q e) :
    Sound G D (step q e) := by
  cases e with
  | query => exact h
  | raise a k =>
    refine ⟨h.sub, h.nodup, h.symm, h.loopless, fun v => ?_⟩
    by_cases hv : v = a
    · simpa [step, hv] using he.2
    · simpa [step, hv] using h.bound v
  | delete a b =>
    have hab : a ≠ b := by rintro rfl; exact h.loopless _ he
    have key (v u : Fin n) : u ∈ (step q (.delete a b)).live v ↔
        u ∈ q.live v ∧ ¬ (v = a ∧ u = b ∨ v = b ∧ u = a) := by
      simp only [step]
      split_ifs <;> simp <;> grind
    refine ⟨fun v _ hu => h.sub v ((key _ _).mp hu).1, ?_, ?_,
      fun v hv => h.loopless v ((key _ _).mp hv).1, h.bound⟩
    · intro v
      simp only [step]
      split_ifs
      · exact (h.nodup v).filter _
      · exact (h.nodup v).filter _
      · exact h.nodup v
    intro u v hu
    obtain ⟨hu, hn⟩ := (key _ _).mp hu
    exact (key _ _).mpr ⟨h.symm u v hu, by grind⟩

private theorem entry_unchanged {e : HeapEvent (Fin n)} {v u : Fin n}
    (h : Sound G D q) (hne : target q v e ≠ some u) :
    entry q v u = entry (step q e) v u := by
  cases e with
  | query => rfl
  | delete a b =>
    simp only [target] at hne
    simp only [entry, step]
    split_ifs at * <;> grind
  | raise a k =>
    by_cases ha : u = a
    · subst u
      have hh : a ∉ q.live v := fun hv => hne (by simp [target, h.symm _ _ hv])
      simp [entry, step, hh]
    · simp [entry, step, ha]

private theorem target_increases {e : HeapEvent (Fin n)} {v u : Fin n}
    (h : Sound G D q) (he : legal D q e) (ht : target q v e = some u) :
    u ∈ (G.adjacency v).toFinset ∧ rank D (entry q v u) < rank D (entry (step q e) v u) := by
  cases e with
  | query => contradiction
  | delete a b =>
    change b ∈ q.live a at he
    simp only [target] at ht
    split_ifs at ht with h₁ h₂
    · cases ht
      subst v
      refine ⟨h.sub a he, ?_⟩
      simpa [entry, step, he, rank] using
        (show q.level u < D + 2 from Nat.lt_succ_of_le (h.bound u))
    · cases ht
      subst v
      have hb := h.symm _ _ he
      refine ⟨h.sub b hb, ?_⟩
      simpa [entry, step, h₁, hb, rank] using
        (show q.level u < D + 2 from Nat.lt_succ_of_le (h.bound u))
  | raise a k =>
    simp only [target] at ht
    split at ht
    · rename_i hv
      cases ht
      have ha := h.symm _ _ hv
      exact ⟨h.sub v ha, by simpa [entry, step, rank, ha] using he.1⟩
    · contradiction

private def weight (G : DirectedAdjacency (Fin n)) (D : ℕ) (q : State n) (v : Fin n) : ℕ :=
  ∑ u ∈ (G.adjacency v).toFinset, rank D (entry q v u)

private theorem weight_le (h : Sound G D q) (v : Fin n) :
    weight G D q v ≤ (D + 2) * (G.adjacency v).toFinset.card := by
  suffices weight G D q v ≤ ∑ _u ∈ (G.adjacency v).toFinset, (D + 2) by
    simpa [mul_comm] using this
  apply Finset.sum_le_sum
  intro u _
  unfold entry
  split
  · exact (h.bound u).trans (Nat.le_succ _)
  · exact le_rfl

/-- Use `Nat.lt_pow_succ_log_self`, `Nat.pow_log_le_self`, and `Nat.log_mono_right`
on the distinct neighbor count. The extra leaf allowance covers an isolated vertex. -/
private theorem dims (G : DirectedAdjacency (Fin n)) (v : Fin n) :
    (slots G v).length ≤ 2 ^ height G v ∧
    2 ^ height G v ≤ 2 * (G.adjacency v).toFinset.card + 1 ∧
    height G v ≤ Nat.log 2 n + 1 := by
  have hn := Finset.card_le_univ (G.adjacency v).toFinset
  rw [Fintype.card_fin, List.card_toFinset] at hn
  rw [List.card_toFinset]
  unfold height slots
  dsimp only
  split
  · rename_i h
    simp [h]
  · rename_i h
    refine ⟨(Nat.lt_pow_succ_log_self (by decide) _).le, ?_,
      Nat.succ_le_succ (Nat.log_mono_right hn)⟩
    rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h)).trans (Nat.le_succ _)

private def built (G : DirectedAdjacency (Fin n)) (D : ℕ) (q : State n) : Forest G :=
  fun v => (build D (height G v) (contents G q v)).1

/-- Apply `List.getElem?_idxOf` at a permanent slot, whether or not its edge is live. -/
private theorem handle {v u : Fin n} (hu : u ∈ (G.adjacency v).toFinset) :
    (slots G v).idxOf u < 2 ^ height G v ∧
    ∀ q : State n, contents G q v ((slots G v).idxOf u) = entry q v u := by
  have hm : u ∈ slots G v := List.mem_dedup.mpr (List.mem_toFinset.mp hu)
  refine ⟨(List.idxOf_lt_length_iff.mpr hm).trans_le (dims G v).1, fun q => ?_⟩
  simp only [contents, List.getElem?_idxOf hm, Option.bind_some]

-- Pointwise specification, including rows skipped by the sparse traversal.
private def update (G : DirectedAdjacency (Fin n)) (I : Index G) (D : ℕ) (q : State n)
    (e : HeapEvent (Fin n)) (t : Forest G) (v : Fin n) :
    Tree (Fin n) (height G v) × ℕ :=
  match target q v e with
  | none => (t v, 0)
  | some u => repair D (t v) (I.pos v u) (entry (step q e) v u)

private theorem update_spec (I : Index G) {e : HeapEvent (Fin n)}
    (h : Sound G D q) (he : legal D q e) (v : Fin n) :
    let p := update G I D q e (built G D q) v
    p.1 = built G D (step q e) v ∧
      weight G D q v * (Nat.log 2 n + 1) + p.2 ≤ weight G D (step q e) v * (Nat.log 2 n + 1) := by
  simp only [update]
  cases ht : target q v e with
  | none =>
    have eq : entry q v = entry (step q e) v :=
      funext fun u => entry_unchanged h (by rw [ht]; nofun)
    have hc : contents G q v = contents G (step q e) v := by
      funext i
      simp only [contents, eq]
    simp [built, hc, weight, eq]
  | some u =>
    dsimp only
    obtain ⟨hu, hu'⟩ := target_increases h he ht
    have pos : I.pos v u = (slots G v).idxOf u := by
      obtain ⟨hj, hw⟩ := List.getElem?_eq_some_iff.mp
        (I.lookup v u (List.mem_dedup.mpr (List.mem_toFinset.mp hu)))
      conv_rhs => rw [← hw]
      exact ((List.nodup_dedup _).idxOf_getElem _ hj).symm
    rw [pos]
    obtain ⟨hi, key⟩ := handle hu
    have eq (w : Fin n) (hw : w ≠ u) : entry q v w = entry (step q e) v w :=
      entry_unchanged h (by simpa [ht] using hw.symm)
    constructor
    · rw [← key (step q e)]
      apply repair_build D _ _ hi
      intro j hj
      unfold contents
      cases ha : (slots G v)[j]? with
      | none => rfl
      | some w =>
        apply eq
        rintro rfl
        obtain ⟨hj', hw⟩ := List.getElem?_eq_some_iff.mp ha
        apply hj
        rw [← hw]
        exact ((List.nodup_dedup _).idxOf_getElem _ hj').symm
    · have hlt : weight G D q v < weight G D (step q e) v := by
        refine Finset.sum_lt_sum (fun w _ => ?_) ⟨u, hu, hu'⟩
        by_cases hw : w = u
        · exact hw.symm ▸ hu'.le
        · rw [eq w hw]
      rw [repair_cost]
      refine (Nat.add_le_add_left (dims G v).2.2 _).trans ?_
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hlt

private theorem root_correct (h : Sound G D q) (v : Fin n) :
    minimumAt D q v (answer D (root (built G D q v))) := by
  obtain ⟨⟨i, _, hi⟩, least⟩ := root_spec D (height G v) (contents G q v)
  let x := root (built G D q v)
  have attain : x = contents G q v i := hi
  have low (u : Fin n) (hu : u ∈ q.live v) : rank D x ≤ q.level u := by
    obtain ⟨hi', hk⟩ := handle (h.sub v hu)
    have hh := least _ hi'
    rwa [hk, entry, ite_eq_left hu, rank] at hh
  change minimumAt D q v (answer D x)
  cases hx : x with
  | none =>
    have empty (u : Fin n) (hu : u ∈ q.live v) : False := by
      have hh := low u hu
      rw [hx, rank] at hh
      exact (Nat.not_succ_le_self _ (hh.trans (h.bound u)))
    exact ⟨le_rfl, fun u hu => (empty u hu).elim,
      rfl, List.eq_nil_iff_forall_not_mem.mpr empty⟩
  | some y =>
    rw [hx, contents] at attain
    obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp attain.symm
    unfold entry at hu
    split at hu
    · rename_i hv
      cases hu
      exact ⟨h.bound u, fun w hw => by simpa [hx, rank, answer] using low w hw, hv, rfl⟩
    · contradiction

private theorem collect_spec {m : ℕ} {β : Fin m → Type} (p : (v : Fin m) → β v × ℕ) :
    collect p = (fun v => (p v).1, ∑ v, (p v).2) := by
  induction m with
  | zero =>
    apply Prod.ext
    · funext v
      exact Fin.elim0 v
    · simp [collect]
  | succ m ih =>
    simp only [collect, ih (β := fun i => β i.succ) (fun i => p i.succ), Fin.sum_univ_succ]
    refine Prod.ext ?_ rfl
    funext v
    cases v using Fin.cases <;> simp

private theorem applyAt_spec (t : Forest G) (p : (v : Fin n) → Tree (Fin n) (height G v) × ℕ)
    (vs : List (Fin n)) (hn : vs.Nodup) :
    (∀ v, (applyAt G t p vs).1 v = if v ∈ vs then (p v).1 else t v) ∧
      (applyAt G t p vs).2 = ∑ v ∈ vs.toFinset, (p v).2 := by
  induction vs with
  | nil => simp [applyAt]
  | cons v vs ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨ha, hc⟩ := ih hn
    constructor
    · intro u
      by_cases h : u = v
      · subst u
        simp [applyAt]
      · simp [applyAt, h, ha]
    · have h : v ∉ vs.toFinset := by simp [hv]
      simp only [applyAt, hc, List.toFinset_cons, Finset.sum_insert h]

private theorem affected_spec (I : Index G) {e : HeapEvent (Fin n)} (t : Forest G)
    (h : Sound G D q) (he : legal D q e) :
    let p := update G I D q e t
    applyAt G t (notify G I D e t) (affected q e) = (fun v => (p v).1, ∑ v, (p v).2) := by
  have hn : (affected q e).Nodup := by
    cases e with
    | delete a b =>
      have hab : a ≠ b := by rintro rfl; exact h.loopless _ he
      simp [affected, hab]
    | raise u _ => exact h.nodup u
    | query => exact List.nodup_nil
  have away (v : Fin n) (hv : v ∉ affected q e) :
      update G I D q e t v = (t v, 0) := by
    have ht : target q v e = none := by
      cases e <;> simp [affected] at hv <;> simp [target, *]
    simp [update, ht]
  have atKey (v : Fin n) (hv : v ∈ affected q e) :
      notify G I D e t v = update G I D q e t v := by
    cases e with
    | delete a b =>
      simp only [affected, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp [notify, update, target, entry, step]
      · have hne : v ≠ a := by rintro rfl; exact h.loopless _ he
        simp [notify, update, target, entry, step, hne]
    | raise u k =>
      change v ∈ q.live u at hv
      simp [notify, update, target, hv, entry, step, h.symm _ _ hv]
    | query => contradiction
  obtain ⟨ha, hc⟩ := applyAt_spec t (notify G I D e t) _ hn
  apply Prod.ext
  · funext v
    rw [ha]
    split
    · rename_i hv
      exact congrArg Prod.fst (atKey v hv)
    · rename_i hv
      exact (congrArg Prod.fst (away v hv)).symm
  · have hs := Finset.sum_congr (rfl : (affected q e).toFinset = _)
      (fun v hv => congrArg Prod.snd (atKey v (List.mem_toFinset.mp hv)))
    refine hc.trans (hs.trans (Finset.sum_subset (Finset.subset_univ _) ?_))
    intro v _ hv
    rw [away v (by simpa using hv)]

private theorem initial_contents (G : DirectedAdjacency (Fin n)) (initial : Fin n → ℕ)
    (v : Fin n) :
    (fun i : ℕ => (slots G v).toArray[i]?.map (fun u => (initial u, u))) =
      contents G (start G initial) v := by
  funext i
  simp only [List.getElem?_toArray, contents]
  cases hi : (slots G v)[i]? with
  | none => rfl
  | some u =>
    have hu : u ∈ (start G initial).live v := List.mem_iff_getElem?.mpr ⟨_, hi⟩
    simp only [Option.map_some, Option.bind_some, entry, ite_eq_left hu]
    rfl

private def potential (G : DirectedAdjacency (Fin n)) (D : ℕ) (q : State n) : ℕ :=
  ∑ v, weight G D q v * (Nat.log 2 n + 1)

-- Every repaired slot strictly increases its contribution, including a deletion
-- at level D + 1, whose contribution becomes D + 2.
private theorem process_spec (I : Index G) (h : Sound G D q) (ops : List (HeapEvent (Fin n)))
    (hv : valid D q ops) :
    let r := process G I D q (built G D q) ops
    correct D q ops r.1 ∧
      potential G D q + r.2 ≤
        (D + 2) * (∑ v, (G.adjacency v).toFinset.card) * (Nat.log 2 n + 1) := by
  induction ops generalizing q with
  | nil =>
    refine ⟨rfl, ?_⟩
    simp only [process, add_zero, potential, ← Finset.sum_mul, Finset.mul_sum (a := D + 2)]
    exact Nat.mul_le_mul_right _ (Finset.sum_le_sum fun v _ => weight_le h v)
  | cons e es ih =>
    have next := ih (h.advance hv.1) hv.2
    let p := update G I D q e (built G D q)
    have hp : (fun v => (p v).1) = built G D (step q e) :=
      funext fun v => (update_spec I h hv.1 v).1
    have pay : potential G D q + (∑ v, (p v).2) ≤ potential G D (step q e) := by
      unfold potential
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => (update_spec I h hv.1 v).2
    have total := (Nat.add_le_add_right pay
      (process G I D (step q e) (built G D (step q e)) es).2).trans next.2
    rw [Nat.add_assoc] at total
    cases e with
    | query v =>
      exact ⟨⟨_, _, rfl, root_correct h v, next.1⟩, next.2⟩
    | delete a b | raise a b =>
      dsimp only [process, correct]
      rw [affected_spec I _ h hv.1]
      dsimp only
      unfold p at hp
      rw [hp]
      exact ⟨next.1, total⟩

end Heap

open Heap

/-- **Heap overhead for bounded-depth Even–Shiloach trees.** For a loopless symmetric
adjacency on `Fin n`, source `s`, and depth `D`, initialize levels from BFS, encoding
unreachable vertices and distances above `D` by `D + 1`. For every valid sequence of
live undirected edge deletions, strict level increases through `D + 1`, and queries,
the neighbor heaps return the current minimum level and a vertex attaining it, or
`(D + 1, none)` for an empty neighborhood.

Writing `A` for the sum of the distinct neighbor counts, building and maintaining the
heaps takes at most `2 * A + (D + 2) * A * (⌊log₂ n⌋ + 1)` heap comparisons. This
counts comparisons in the tournament heaps, with BFS and incidence indexing separate.
The bound is derived here. -/
public theorem heapMaintenance_bound (G : DirectedAdjacency (Fin n)) (s : Fin n) (D : ℕ)
    (symm : ∀ u v, G.Edge u v → G.Edge v u) (loopless : ∀ v, ¬G.Edge v v)
    (ops : List (HeapEvent (Fin n))) :
    let initial := fun v => min (D + 1) (((BreadthFirstSearch.bfs G s).distance v).getD (D + 1))
    let A := ∑ v : Fin n, (G.adjacency v).toFinset.card
    ValidHeapEvents G D initial ops →
      ∃ run : HeapRun G D initial ops, run.answersCorrect ∧
        run.comparisons ≤ 2 * A + (D + 2) * A * (Nat.log 2 n + 1) := by
  intro initial A hv
  let q := start G initial
  have h : Sound G D q := by
    refine ⟨fun _ _ hu => List.mem_toFinset.mpr (List.mem_dedup.mp hu),
      fun _ => List.nodup_dedup _, ?_, ?_, fun _ => min_le_left _ _⟩
    · exact fun u v hu => List.mem_dedup.mpr (symm v u (List.mem_dedup.mp hu))
    · exact fun v hv => loopless v (List.mem_dedup.mp hv)
  have init : (∑ v, (build D (height G v) (contents G q v)).2) ≤ 2 * A := by
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    exact Nat.le_of_succ_le_succ ((build_cost D _ _).le.trans (dims G v).2.1)
  obtain ⟨ok, cost⟩ := process_spec (index G) h ops hv
  let r := execute G D initial ops
  refine ⟨⟨r.1, r.2, rfl⟩, ?_, ?_⟩
  · change correct D q ops r.1
    simp only [r, execute, collect_spec, initial_contents]
    exact ok
  · change r.2 ≤ _
    simp only [r, execute, collect_spec, initial_contents]
    exact Nat.add_le_add init ((Nat.le_add_left _ _).trans cost)

end Cslib.Algorithms.Lean.EvenShiloach
