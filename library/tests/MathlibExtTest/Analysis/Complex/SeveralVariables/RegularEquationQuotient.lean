/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.MultiplicativeCousin
import MathlibExt.Analysis.Complex.SeveralVariables.RegularEquationQuotient
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the quotient of two regular holomorphic equations

* The quotients of regular equations on an open cover are multiplicative Cousin data.
* In `ℂ²` the equations `z₀ exp z₁` and `z₀` define the same hypersurface and satisfy the
  hypotheses.
* The condition on the differentials cannot be dropped: `z ^ 2` and `z` have the same zero in `ℂ`,
  but `z ^ 2` is not `z` times a holomorphic function without zeros.
-/

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.RegularEquationQuotient

open MathlibExt.SeveralComplexVariables Set Topology

/-- On an open cover of `U`, let regular equations `g i` define the same hypersurface `M`. Their
quotients are multiplicative Cousin data. -/
example {n : ℕ} {ι : Type} {U M : Set (Fin n → ℂ)} {V : ι → Set (Fin n → ℂ)}
    {g : ι → (Fin n → ℂ) → ℂ} (hV : ∀ i, IsOpen (V i)) (hU : ⋃ i, V i = U)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (V i)) (hM : ∀ i, ∀ z ∈ V i, g i z = 0 ↔ z ∈ M)
    (hd : ∀ i, ∀ z ∈ V i, fderiv ℂ (g i) z ≠ 0) :
    ∃ h, IsMultiplicativeCousinData U V h ∧
      ∀ i j, ∀ z ∈ V i ∩ V j, g i z = h i j z * g j z := by
  choose h hh h0 _ hmul using fun i j => exists_differentiableOn_ne_zero_eq_mul_of_fderiv_ne_zero
    (M := M) ((hV i).inter (hV j)) ((hg i).mono inter_subset_left)
    ((hg j).mono inter_subset_right) (fun z hz => hM i z hz.1) (fun z hz => hM j z hz.2)
    (fun z hz => hd i z hz.1) fun z hz => hd j z hz.2
  -- On the hypersurface, compare differentials.
  have hfd (i j) (z) (hz : z ∈ V i ∩ V j) (hzM : z ∈ M) :
      fderiv ℂ (g i) z = h i j z • fderiv ℂ (g j) z := by
    have hW := ((hV i).inter (hV j)).mem_nhds hz
    have he : g i =ᶠ[𝓝 z] h i j * g j := by
      filter_upwards [hW] with w hw using hmul i j w hw
    rw [he.fderiv_eq, fderiv_mul ((hh i j).differentiableAt hW)
      ((hg j).differentiableAt ((hV j).mem_nhds hz.2))]
    exact ContinuousLinearMap.ext fun v => by simp [(hM j z hz.2).mpr hzM]
  refine ⟨h, ⟨hV, hU, hh, fun i j z hz => ?_, fun i j k z hz => ?_⟩, hmul⟩
  · by_cases hzM : z ∈ M
    · refine smul_left_injective ℂ (hd i z hz.1) ?_
      change (h i j z * h j i z) • fderiv ℂ (g i) z = (1 : ℂ) • fderiv ℂ (g i) z
      rw [mul_smul, ← hfd j i z hz.symm hzM, ← hfd i j z hz hzM, one_smul]
    · refine mul_right_cancel₀ (fun h => hzM ((hM i z hz.1).mp h)) ?_
      rw [mul_assoc, ← hmul j i z hz.symm, ← hmul i j z hz, one_mul]
  · obtain ⟨⟨hi, hj⟩, hk⟩ := hz
    by_cases hzM : z ∈ M
    · refine smul_left_injective ℂ (hd i z hi) ?_
      change (h i j z * h j k z * h k i z) • fderiv ℂ (g i) z = (1 : ℂ) • fderiv ℂ (g i) z
      rw [mul_smul, ← hfd k i z ⟨hk, hi⟩ hzM, mul_smul, ← hfd j k z ⟨hj, hk⟩ hzM,
        ← hfd i j z ⟨hi, hj⟩ hzM, one_smul]
    · refine mul_right_cancel₀ (fun h => hzM ((hM i z hi).mp h)) ?_
      rw [mul_assoc, ← hmul k i z ⟨hk, hi⟩, mul_assoc, ← hmul j k z ⟨hj, hk⟩,
        ← hmul i j z ⟨hi, hj⟩, one_mul]

/-- In `ℂ²`, the regular equations `z₀ exp z₁` and `z₀` of the line `z₀ = 0` differ by a
holomorphic function without zeros. -/
example : ∃ h : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ h univ ∧ (∀ z ∈ univ, h z ≠ 0) ∧
    (∀ z ∈ univ \ {z : Fin 2 → ℂ | z 0 = 0}, h z = z 0 * Complex.exp (z 1) / z 0) ∧
    ∀ z ∈ univ, z 0 * Complex.exp (z 1) = h z * z 0 := by
  have h0 (z : Fin 2 → ℂ) : HasFDerivAt (fun z : Fin 2 → ℂ => z 0)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) z := hasFDerivAt_apply 0 z
  have h1 (z : Fin 2 → ℂ) : HasFDerivAt (fun z : Fin 2 → ℂ => z 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) z := hasFDerivAt_apply 1 z
  have h2 (z : Fin 2 → ℂ) := (h0 z).mul (h1 z).cexp
  refine exists_differentiableOn_ne_zero_eq_mul_of_fderiv_ne_zero isOpen_univ
    (fun z _ => (h2 z).differentiableAt.differentiableWithinAt)
    (fun z _ => (h0 z).differentiableAt.differentiableWithinAt)
    (fun z _ => by simp) (fun z _ => Iff.rfl) (fun z _ h => ?_) fun z _ h => ?_
  · have := congrArg (fun L => L (Pi.single 0 1)) ((h2 z).fderiv.symm.trans h)
    simp at this
  · have := congrArg (fun L => L (Pi.single 0 1)) ((h0 z).fderiv.symm.trans h)
    simp at this

/-- In `ℂ`, the equation `z ^ 2` for `{0}` is not regular, and it is not a holomorphic function
without zeros times `z`. -/
example : ¬ ∃ h : (Fin 1 → ℂ) → ℂ, DifferentiableOn ℂ h univ ∧ (∀ z ∈ univ, h z ≠ 0) ∧
    ∀ z ∈ univ, z 0 ^ 2 = h z * z 0 := by
  rintro ⟨h, hh, h0, hmul⟩
  have hc : Continuous fun t : ℂ => h fun _ => t :=
    (differentiableOn_univ.mp hh).continuous.comp (continuous_pi fun _ => continuous_id)
  have he : (fun t : ℂ => h fun _ => t) = id := by
    refine hc.ext_on (dense_compl_singleton 0) continuous_id fun t ht => ?_
    exact mul_right_cancel₀ (b := t) ht ((hmul (fun _ => t) trivial).symm.trans (sq t))
  exact h0 (fun _ => 0) trivial (congrFun he 0)

end MathlibExtTest.Analysis.Complex.SeveralVariables.RegularEquationQuotient
