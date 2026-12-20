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

A finite tree stores the potentially live expressions. Lookup returns false at every
unlisted site. Checking the Moore influence sites and the target's listed sites suffices
to establish a whole-plane step, including the unbounded region outside the data.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
  `gol_sim_okScript.sml`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife.Symbolic

/-- A finite symbolic lookup tree. Balancing affects computation cost, but is not needed
for the theorem that lookup is false away from the listed sites. -/
inductive Sparse where
  | empty
  | node (position : Point) (value : Expr) (left right : Sparse)
  deriving DecidableEq

/-- Lexicographic order used to select a branch in a sparse lookup tree. -/
def pointLt (p q : Point) : Prop := p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1

instance (p q : Point) : Decidable (pointLt p q) := inferInstanceAs
  (Decidable (p 0 < q 0 ∨ p 0 = q 0 ∧ p 1 < q 1))

/-- Interpret a sparse tree as a symbolic field, with dead cells outside its data. -/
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

/-- Renaming sparse data agrees with renaming the whole-plane symbolic lookup. -/
theorem Sparse.lookup_rename (s : Sparse) (f : Variable → Variable) (p : Point) :
    (s.rename f).lookup p = (s.lookup p).rename f := by
  induction s with
  | empty => rfl
  | node q value left right ihl ihr =>
    by_cases hp : p = q
    · simp [rename, lookup, hp]
    · by_cases hl : pointLt p q <;> simp [rename, lookup, hp, hl, ihl, ihr]

/-- Sparse variable renaming is interpreted by advancing or reassigning the environment. -/
theorem Sparse.state_rename (s : Sparse) (f : Variable → Variable) (env : Environment) :
    (s.rename f).lookup.state env = s.lookup.state (env ∘ f) := by
  ext p
  change ((s.rename f).lookup p).eval env = true ↔ (s.lookup p).eval (env ∘ f) = true
  rw [s.lookup_rename, Expr.eval_rename]

/-- All positions mentioned by a sparse tree, whether or not its search order is correct. -/
def Sparse.points : Sparse → List Point
  | .empty => []
  | .node p _ left right => p :: (left.points ++ right.points)

/-- An unlisted cell is dead under every stream assignment. -/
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

/-- Every cell whose local rule may read a listed source expression. -/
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

/-- A finite check of the geometric predicate at every possible influence site. -/
def Sparse.checkInfluence (s : Sparse) (area : Point → Prop) [DecidablePred area] : Bool :=
  s.influencePoints.all fun p => decide (area p)

/-- Finite geometric checks prove the GOL-IO influence bound for arbitrary streams. -/
theorem Sparse.influence_subset_of_checkInfluence {s : Sparse} {area : Point → Prop}
    [DecidablePred area] (h : s.checkInfluence area = true) (env : Environment) :
    influence (s.lookup.state env) ⊆ {p | area p} := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p (s.influence_state_subset env hp))

/-- Finite sites checked for a proposed ordinary Game of Life transition. -/
def Sparse.checkPoints (source target : Sparse) : List Point :=
  source.influencePoints ++ target.points

/-- Check all local truth tables on the source influence list and the target data. -/
def Sparse.checkStep (source target : Sparse) : Bool :=
  (source.checkPoints target).all fun p =>
    checkCell (fun i => source.lookup (p + mooreOffsets i)) (target.lookup p)

/-- A proof for every site in a finite check list. Individual local certificates can be
shared between repeated sites and repeated neighbourhood shapes. -/
def Sparse.CheckedList (source target : Sparse) : List Point → Prop
  | [] => True
  | p :: ps => checkCell (fun i => source.lookup (p + mooreOffsets i)) (target.lookup p) = true ∧
    source.CheckedList target ps

/-- A list of checked local transitions implies the Boolean finite check. -/
theorem Sparse.all_of_checkedList (source target : Sparse) (ps : List Point)
    (h : source.CheckedList target ps) :
    ps.all (fun p => checkCell (fun i => source.lookup (p + mooreOffsets i)) (target.lookup p)) =
      true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.all_cons, h.1, ih h.2, Bool.true_and]

/-- Shared proofs of local transitions establish the ordinary sparse step checker. -/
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

/-- A successful finite sparse check proves a simultaneous update on all of ℤ².
The theorem explicitly handles every site outside the checked finite list. -/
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
