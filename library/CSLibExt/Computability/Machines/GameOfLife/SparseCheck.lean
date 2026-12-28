/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.CellCheck
public import CSLibExt.Computability.Machines.GameOfLife.Locality

/-!
# Kernel-checked sparse symbolic transitions on the infinite plane

An unrestricted finite tree stores symbolic expressions; it need not be sorted or balanced.
Lookup follows equality and lexicographic branch tests and returns the literal false
expression at an empty tree. Unlisted sites always have that result; a listed site may also
be missed in a tree with incorrect search order. Checking the Moore influence sites and the
target's listed sites suffices
to establish a whole-plane step, including the unbounded region outside the data.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
  `gol_sim_okScript.sml`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife.Symbolic

/-- An unrestricted finite tree: either empty, or a node with a position, expression and
two child trees. No sorting, uniqueness or balancing condition is imposed. -/
inductive Sparse where
  | empty
  | node (position : Point) (value : Expr) (left right : Sparse)
  deriving DecidableEq

/-- Lexicographic order used to select a branch in a sparse lookup tree. -/
def pointLt (p q : Point) : Prop := p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1

instance decidablePointLt (p q : Point) : Decidable (pointLt p q) := inferInstanceAs
  (Decidable (p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1))

-- Without search-order invariants, lookup can miss a listed position.
/-- Search the tree at a query: an empty tree returns `.const false`; at a node, equality
with its position returns its expression, a lexicographically smaller query searches left,
and every other query searches right. -/
def Sparse.lookup : Sparse → Field
  | .empty, _ => .const false
  | .node q value left right, p =>
    if p = q then value else if pointLt p q then left.lookup p else right.lookup p

/-- An empty sparse tree represents the empty physical configuration. -/
@[simp] theorem Sparse.empty_state (env : Environment) :
    Sparse.empty.lookup.state env = ∅ := by
  ext p
  simp [Field.state, alive, lookup, Expr.eval]

/-- Rename every expression while retaining the sparse tree's spatial structure. -/
def Sparse.rename (f : Variable → Variable) : Sparse → Sparse
  | .empty => .empty
  | .node p value left right => .node p (value.rename f) (left.rename f) (right.rename f)

/-- At every point `p`, looking up `s.rename f` yields `(s.lookup p).rename f` for any
variable map `f`. -/
theorem Sparse.lookup_rename (s : Sparse) (f : Variable → Variable) (p : Point) :
    (s.rename f).lookup p = (s.lookup p).rename f := by
  induction s with
  | empty => rfl
  | node q value left right ihl ihr =>
    by_cases hp : p = q
    · simp [rename, lookup, hp]
    · by_cases hl : pointLt p q <;> simp [rename, lookup, hp, hl, ihl, ihr]

/-- For any variable map `f`, including non-injective maps, renaming the sparse tree and
evaluating it under `env` gives its original state under the assignment `v ↦ env (f v)`. -/
theorem Sparse.state_rename (s : Sparse) (f : Variable → Variable) (env : Environment) :
    (s.rename f).lookup.state env = s.lookup.state (env ∘ f) := by
  ext p
  change ((s.rename f).lookup p).eval env = true ↔ (s.lookup p).eval (env ∘ f) = true
  rw [s.lookup_rename, Expr.eval_rename]

/-- List all node positions in root-left-right traversal order, retaining repetitions,
whether or not the search order is correct. -/
def Sparse.points : Sparse → List Point
  | .empty => []
  | .node p _ left right => p :: (left.points ++ right.points)

/-- At any unlisted position, lookup equals the literal expression `.const false`,
independently of evaluation or stream assignment. -/
theorem Sparse.lookup_of_not_mem (s : Sparse) {p : Point} (h : p ∉ s.points) :
    s.lookup p = .const false := by
  induction s with
  | empty => rfl
  | node q value left right ihl ihr =>
    have hpq : p ≠ q := by
      intro he
      apply h
      simp [points, he]
    have hl : p ∉ left.points := fun hp => h (by simp [points, hp])
    have hr : p ∉ right.points := fun hp => h (by simp [points, hp])
    simp only [lookup, ite_eq_right hpq]
    split
    · exact ihl hl
    · exact ihr hr

/-- For each position `p` in root-left-right order, list the nine `p - mooreOffsets i`
positions in increasing index order. Concatenate these lists and retain all repetitions. -/
def Sparse.influencePoints (s : Sparse) : List Point :=
  s.points.flatMap fun p => List.ofFn fun i : Fin 9 => p - mooreOffsets i

/-- A site outside the finite influence list reads only false symbolic expressions. -/
theorem Sparse.lookup_neighbor_of_not_mem {s : Sparse} {p : Point}
    (h : p ∉ s.influencePoints) (i : Fin 9) :
    s.lookup (p + mooreOffsets i) = .const false := by
  apply s.lookup_of_not_mem
  intro hp
  apply h
  apply List.mem_flatMap.mpr
  refine ⟨p + mooreOffsets i, hp, ?_⟩
  simp only [List.mem_ofFn]
  exact ⟨i, by simp⟩

/-- The finite Moore list contains the entire influence area in every environment. -/
theorem Sparse.influence_state_subset (s : Sparse) (env : Environment) :
    influence (s.lookup.state env) ⊆ {p | p ∈ s.influencePoints} := by
  intro p hp
  by_contra hn
  have hd : ∀ i : Fin 9, (s.lookup (p + mooreOffsets i)).eval env = false := by
    intro i
    rw [Sparse.lookup_neighbor_of_not_mem hn i]
    rfl
  rcases hp with hp | ⟨i, hp⟩
  · change (s.lookup p).eval env = true at hp
    have h0 := hd 0
    simp only [mooreOffsets_zero, add_zero] at h0
    rw [h0] at hp
    contradiction
  · change (s.lookup (p + neighborOffsets i)).eval env = true at hp
    have hi := hd i.succ
    simp only [mooreOffsets_succ] at hi
    rw [hi] at hp
    contradiction

/-- Test the decidable predicate `area` at every entry of `influencePoints`, including
repetitions; the empty list passes. This tests the list, not just the actual influence area. -/
def Sparse.checkInfluence (s : Sparse) (area : Point → Prop) [DecidablePred area] : Bool :=
  s.influencePoints.all fun p => decide (area p)

-- A single node at `(0,0)` with `.const false` and two empty children has nine
-- influence-list entries and empty actual influence for every environment.
/-- If `s.checkInfluence area = true`, then every site in the actual influence area of
`s.lookup.state env` satisfies `area`, for every Boolean assignment `env`. -/
theorem Sparse.influence_subset_of_checkInfluence {s : Sparse} {area : Point → Prop}
    [DecidablePred area] (h : s.checkInfluence area = true) (env : Environment) :
    influence (s.lookup.state env) ⊆ {p | area p} := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p (s.influence_state_subset env hp))

/-- Append the target's root-left-right position list to the source's influence list
(nine `p - mooreOffsets i` entries per source position, in offset order), retaining repeats. -/
def Sparse.checkPoints (source target : Sparse) : List Point :=
  source.influencePoints ++ target.points

/-- Check local B3/S23 truth tables on `source.influencePoints ++ target.points`,
in that order and retaining repetitions. -/
def Sparse.checkStep (source target : Sparse) : Bool :=
  (source.checkPoints target).all fun p =>
    checkCell (fun i => source.lookup (p + mooreOffsets i)) (target.lookup p)

/-- Conjoin successful local `checkCell` checks for every list entry, including repetitions;
the empty list is `True`. -/
def Sparse.CheckedList (source target : Sparse) : List Point → Prop
  | [] => True
  | p :: ps => checkCell (fun i => source.lookup (p + mooreOffsets i)) (target.lookup p) = true ∧
    source.CheckedList target ps

/-- `source.CheckedList target ps` implies that the Boolean local check succeeds at every
entry of that same list `ps`, including repetitions. -/
theorem Sparse.all_of_checkedList (source target : Sparse) (ps : List Point)
    (h : source.CheckedList target ps) :
    ps.all (fun p => checkCell (fun i => source.lookup (p + mooreOffsets i)) (target.lookup p)) =
      true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.all_cons, h.1, ih h.2, Bool.true_and]

/-- Local checks certified on `source.checkPoints target` give `source.checkStep target = true`:
the source influence list is followed by the target's root-left-right position list. -/
theorem Sparse.checkStep_of_checkedList {source target : Sparse}
    (h : source.CheckedList target (source.checkPoints target)) : source.checkStep target = true :=
  Sparse.all_of_checkedList source target _ h

/-- Finite check lists can be proved in separate chunks without changing their meaning. -/
theorem Sparse.checkedList_append (source target : Sparse) (xs ys : List Point) :
    source.CheckedList target (xs ++ ys) ↔
      source.CheckedList target xs ∧ source.CheckedList target ys := by
  induction xs with
  | nil => simp [CheckedList]
  | cons p ps ih =>
    simp only [List.cons_append, CheckedList, ih]
    exact and_assoc.symm

/-- If `source.checkStep target = true`, then for every Boolean assignment `env`, one
B3/S23 step of the evaluated source equals the target evaluated under that same `env`,
at every site of the infinite plane. -/
theorem Sparse.step_of_checkStep {source target : Sparse}
    (h : source.checkStep target = true) (env : Environment) :
    step (source.lookup.state env) = target.lookup.state env := by
  rw [Field.state, ← alive_globalTrans]
  ext p
  change localRule (fun i => (source.lookup (p + mooreOffsets i)).eval env) = true ↔
    (target.lookup p).eval env = true
  by_cases hp : p ∈ source.checkPoints target
  · have hc := List.all_eq_true.mp h p hp
    rw [(certificate_of_checkCell hc).sound env]
  · have hs : p ∉ source.influencePoints := fun hi => hp (List.mem_append_left _ hi)
    have ht : p ∉ target.points := fun hi => hp (List.mem_append_right _ hi)
    have he : (fun i => (source.lookup (p + mooreOffsets i)).eval env) = fun _ => false := by
      funext i
      rw [Sparse.lookup_neighbor_of_not_mem hs i]
      rfl
    rw [he, target.lookup_of_not_mem ht]
    change localRule (fun _ => false) = true ↔ false = true
    decide

end Cslib.Computability.GameOfLife.Symbolic
