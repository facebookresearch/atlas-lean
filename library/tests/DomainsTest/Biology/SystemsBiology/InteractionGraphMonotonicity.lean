/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.SystemsBiology.InteractionGraphMonotonicity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

namespace Domains.Biology.SystemsBiology.InteractionGraphMonotonicityTest

open MetaMathlibExt Domains.Biology.SystemsBiology.InteractionGraphMonotonicity

/-- The cooperative linear system `ẋ₀ = x₁`, `ẋ₁ = x₀`. -/
noncomputable def swapField : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, x 0]

/-- Each off-diagonal partial derivative of `swapField` is `1` everywhere. -/
theorem partialDeriv_swapField {i j : Fin 2} (hij : i ≠ j) (x : Fin 2 → ℝ) :
    partialDeriv (fun y => swapField y j) i x = 1 := by
  rw [partialDeriv_spec]
  have h : (fun t : ℝ => swapField (x + t • Pi.single i (1 : ℝ)) j) =
      fun t => t + swapField x j := by
    funext t
    fin_cases i <;> fin_cases j <;> simp_all [swapField] <;> ring
  rw [h]
  exact (HasDerivAt.add_const (swapField x j) (hasDerivAt_id (0 : ℝ))).deriv

/-- Each off-diagonal partial derivative of `swapField` is `≥ 0` everywhere or `≤ 0` everywhere. -/
theorem swapField_constSign : ∀ i j : Fin 2, i ≠ j →
    (∀ x, 0 ≤ partialDeriv (fun y => swapField y j) i x) ∨
      (∀ x, partialDeriv (fun y => swapField y j) i x ≤ 0) := fun i j hij =>
  Or.inl fun x => by rw [partialDeriv_swapField hij]; norm_num

/-- The sign vector `(1, 1)` satisfies the orthant sign condition for `swapField`. -/
theorem swapField_orthant : OrthantSignCondition swapField (fun _ => 1) := by
  intro i j hij x
  rw [partialDeriv_swapField hij]
  norm_num

/-- `swapField` is continuously differentiable. -/
theorem contDiff_swapField : ContDiff ℝ 1 swapField := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)
  · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)

/-- The signed graph of `swapField` is balanced. -/
example : (interactionGraph swapField).IsBalanced :=
  (exists_orthantSignCondition_iff_isBalanced swapField_constSign).1 ⟨_, swapField_orthant⟩

/-- The system `ẋ = swapField x` is monotone for the orthant order of the sign vector `(1, 1)`. -/
example : IsOrthantMonotone swapField (fun _ => 1) :=
  (isOrthantMonotone_iff_orthantSignCondition contDiff_swapField).2 swapField_orthant

/-- The monotonicity criterion for `swapField`: the system is monotone for some orthant order. -/
example : ∃ s, IsOrthantMonotone swapField s :=
  (exists_isOrthantMonotone_iff_isBalanced contDiff_swapField swapField_constSign).2
    ((exists_orthantSignCondition_iff_isBalanced swapField_constSign).1 ⟨_, swapField_orthant⟩)

/-- The edge `x₀ → x₁` of the signed graph of `swapField`. -/
noncomputable def edge01 : InteractionEdge swapField :=
  ⟨0, 1, by decide, swapField_constSign 0 1 (by decide), 0, by
    rw [partialDeriv_swapField (by decide)]; norm_num⟩

/-- The signed graph of `swapField` has an edge. -/
instance instNonemptyInteractionEdgeSwapField : Nonempty (InteractionEdge swapField) :=
  ⟨edge01⟩

/-- The edge `x₀ → x₁` of the signed graph of `swapField` has source `x₀`, target `x₁` and sign
`1`. -/
example : (interactionGraph swapField).src edge01 = 0 ∧
    (interactionGraph swapField).tgt edge01 = 1 ∧
    (interactionGraph swapField).label edge01 = 1 := by
  refine ⟨by simp [edge01], by simp [edge01], ?_⟩
  rw [interactionGraph_label]
  simp [edge01, partialDeriv_swapField]

/-- The degree of monotonicity of the signed graph of `swapField` is `1`. -/
example : (interactionGraph swapField).degreeOfMonotonicity = some 1 :=
  (degreeOfMonotonicity_interactionGraph_eq_one_iff swapField_constSign).2 ⟨_, swapField_orthant⟩

/-- The degree of monotonicity of the signed graph of `swapField` is defined and lies in
`(0, 1]`. -/
example : ∃ q, (interactionGraph swapField).degreeOfMonotonicity = some q ∧ q ∈ Set.Ioc 0 1 :=
  degreeOfMonotonicity_interactionGraph_mem_Ioc swapField

/-- Degradation alone, `ẋ = -x` in one dimension: the diagonal term gives no edge. -/
example : IsEmpty (InteractionEdge (n := 1) fun x => -x) :=
  ⟨fun e => e.ne (Subsingleton.elim _ _)⟩

/-- Degradation alone, `ẋ = -x` in one dimension, is monotone for the orthant order of the sign
vector `(1)`. -/
example : IsOrthantMonotone (n := 1) (fun x => -x) (fun _ => 1) :=
  (isOrthantMonotone_iff_orthantSignCondition contDiff_neg).2 fun i j hij =>
    absurd (Subsingleton.elim i j) hij

/-- The testosterone model with all parameters equal to `1` has a negative feedback loop and is
monotone for no orthant order. -/
example : (∃ c : (interactionGraph (testosteroneField 1 1 1 1 1 1 1)).Chain 0 0,
      c.IsDirected ∧ c.parity = -1) ∧
    ¬ ∃ s, IsOrthantMonotone (testosteroneField 1 1 1 1 1 1 1) s :=
  testosterone_negativeLoop_not_isOrthantMonotone one_pos one_pos one_pos

end Domains.Biology.SystemsBiology.InteractionGraphMonotonicityTest
