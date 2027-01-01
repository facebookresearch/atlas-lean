/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm

/-!
# Unit-cost edit distance is a metric

Levenshtein distance with unit-cost insertions, deletions and substitutions is a metric on
lists (Navarro 2001, §2): every operation has an inverse of the same cost, which gives symmetry,
and scripts compose, which gives the triangle inequality. Together with `editDistance_self` and
`editDistance_eq_zero_iff` from `EditDistance.Algorithm` these are the metric axioms for
`d x y = (editDistance x y).ret.distance`.

## Main results

* `EditScript.exists_inverse`: every script has an inverse script of the same cost.
* `EditScript.exists_compose`: two scripts compose into one costing at most their sum.
* `editDistance_comm`: symmetry.
* `editDistance_triangle`: the triangle inequality.
* `editDistance_pos_iff`: positivity off the diagonal.

Not covered: the conditional lower bound of Backurs and Indyk (2015) that edit distance has no
strongly subquadratic algorithm unless the Strong Exponential Time Hypothesis fails; the
repository has no fine-grained complexity framework in which to state it.

## References

* V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Doklady 10 (1966), 707–710.
* R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*, J. ACM 21 (1974).
* G. Navarro, *A guided tour to approximate string matching*, ACM Comput. Surv. 33 (2001),
  31–88.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

variable {α : Type u}

private inductive Execution {α : Type u} : EditScript α → List α → List α → Prop where
  | nil : Execution [] [] []
  | keep (a : α) {s : EditScript α} {x y : List α} :
      Execution s x y → Execution (.keep a :: s) (a :: x) (a :: y)
  | delete (a : α) {s : EditScript α} {x y : List α} :
      Execution s x y → Execution (.delete a :: s) (a :: x) y
  | insert (a : α) {s : EditScript α} {x y : List α} :
      Execution s x y → Execution (.insert a :: s) x (a :: y)
  | substitute (a b : α) {s : EditScript α} {x y : List α} :
      Execution s x y → Execution (.substitute a b :: s) (a :: x) (b :: y)

-- `grind` extends an execution by one step when the longer lists already occur in its goal.
local grind_pattern Execution.keep => Execution s x y, a :: x, a :: y
local grind_pattern Execution.delete => Execution s x y, a :: x
local grind_pattern Execution.insert => Execution s x y, a :: y
local grind_pattern Execution.substitute => Execution s x y, a :: x, b :: y

private theorem Execution.transforms {α : Type u} [BEq α] [LawfulBEq α]
    {s : EditScript α} {x y : List α} (h : Execution s x y) : s.Transforms x y := by
  induction h <;> simp_all [EditScript.Transforms, EditScript.apply?]

private theorem Execution.of_transforms {α : Type u} [BEq α] [LawfulBEq α]
    {s : EditScript α} {x y : List α} (h : s.Transforms x y) : Execution s x y := by
  unfold EditScript.Transforms at h
  fun_induction EditScript.apply? s x generalizing y <;>
    grind [Execution.nil, Option.map_eq_some_iff]

private theorem Execution.inverse {α : Type u} {s : EditScript α} {x y : List α}
    (h : Execution s x y) : ∃ t : EditScript α, Execution t y x ∧ t.cost = s.cost := by
  induction h <;> grind [Execution.nil, EditScript.cost, EditStep.cost]

private theorem Execution.compose {α : Type u} {first second : EditScript α}
    {source middle target : List α} (h₁ : Execution first source middle)
    (h₂ : Execution second middle target) :
    ∃ composed : EditScript α, Execution composed source target ∧
      composed.cost ≤ first.cost + second.cost := by
  induction h₁ generalizing second target with
  | nil => exact ⟨second, h₂, by simp [EditScript.cost]⟩
  | delete => grind [EditScript.cost, EditStep.cost]
  | _ =>
    generalize hm : List.cons _ _ = middle at h₂
    induction h₂ <;> grind [EditScript.cost, EditStep.cost]

/-- Every script has an inverse of the same cost (swap insertions and deletions, reverse
substitutions). -/
theorem EditScript.exists_inverse [BEq α] [LawfulBEq α] {script : EditScript α}
    {source target : List α} (h : script.Transforms source target) :
    ∃ inverse : EditScript α, inverse.Transforms target source ∧
      inverse.cost = script.cost :=
  (Execution.of_transforms h).inverse.imp fun _ h => ⟨h.1.transforms, h.2⟩

/-- Two scripts compose into one whose cost is at most the sum of their costs. -/
theorem EditScript.exists_compose [BEq α] [LawfulBEq α] {first second : EditScript α}
    {source middle target : List α} (h₁ : first.Transforms source middle)
    (h₂ : second.Transforms middle target) :
    ∃ composed : EditScript α, composed.Transforms source target ∧
      composed.cost ≤ first.cost + second.cost :=
  ((Execution.of_transforms h₁).compose (Execution.of_transforms h₂)).imp
    fun _ h => ⟨h.1.transforms, h.2⟩


private theorem editDistance_le_comm [BEq α] [LawfulBEq α] (x y : List α) :
    (editDistance y x).ret.distance ≤ (editDistance x y).ret.distance := by
  obtain ⟨inverse, hinv, hcost⟩ :=
    EditScript.exists_inverse (editDistance_script_applies x y)
  calc (editDistance y x).ret.distance ≤ inverse.cost := editDistance_minimal y x inverse hinv
    _ = (editDistance x y).ret.distance := by rw [hcost, editDistance_script_cost]

/-- **Symmetry** of unit-cost edit distance. -/
theorem editDistance_comm [BEq α] [LawfulBEq α] (x y : List α) :
    (editDistance x y).ret.distance = (editDistance y x).ret.distance :=
  Nat.le_antisymm (editDistance_le_comm y x) (editDistance_le_comm x y)

/-- **The triangle inequality** for unit-cost edit distance. -/
theorem editDistance_triangle [BEq α] [LawfulBEq α] (x y z : List α) :
    (editDistance x z).ret.distance ≤
      (editDistance x y).ret.distance + (editDistance y z).ret.distance := by
  obtain ⟨composed, hcomp, hcost⟩ := EditScript.exists_compose
    (editDistance_script_applies x y) (editDistance_script_applies y z)
  calc (editDistance x z).ret.distance ≤ composed.cost :=
        editDistance_minimal x z composed hcomp
    _ ≤ _ := by rwa [editDistance_script_cost, editDistance_script_cost] at hcost

/-- Distinct lists are at positive distance. -/
theorem editDistance_pos_iff [BEq α] [LawfulBEq α] (x y : List α) :
    0 < (editDistance x y).ret.distance ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, editDistance_eq_zero_iff]

end Cslib.Algorithms.Lean
