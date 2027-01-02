/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/OAI/MathematicalPhysics/PlanarAnderson/Spectrum.lean`
(OpenAI, `openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`):
Copyright (c): no holder is named in the upstream source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: `mem_reindex`, `permute`, `inner_permute`, `hopping_selfAdjoint`,
`uniform_probability`, `bounded_ae`, and the existence and self-adjointness proof in
`anderson_exists_ae`.

`lean/ComparatorChallenges/PlanarAndersonSpectrum.lean`
(OpenAI, `openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`):
Copyright (c): no holder is named in the upstream source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the product disorder law and the coordinate formula.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

/-!
# The square-lattice Anderson operator

For $h>0$, independent uniform potentials on $[-h,h]$ almost surely give a bounded
self-adjoint Anderson operator on $\ell^2(\mathbb Z^2;\mathbb C)$. Opposite lattice shifts
are adjoints, and multiplication by the real potential is self-adjoint. The hopping term
uses the adjacency convention, with no diagonal shift. There is no spectral conclusion.

## References

* OpenAI, [The nearest-neighbor Anderson operator on the square lattice and its
  almost-sure spectral interval](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/PlanarAnderson/Spectrum.lean#L47-L203),
  the bounded-realization argument and the existence and self-adjointness clauses of
  `OAI.PlanarAnderson.anderson_exists_ae`.
* OpenAI, [PlanarAndersonSpectrum](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarAndersonSpectrum.lean#L11-L28),
  the existence and self-adjointness clauses of `OAI.PlanarAnderson.anderson_spectrum_ae`.
-/

namespace Domains.Physics.QuantumMechanics.PlanarAndersonOperator

open MeasureTheory
open scoped ENNReal InnerProductSpace lp

private noncomputable def reindex (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    ℓ²(ℤ × ℤ, ℂ) →ₗᵢ[ℂ] ℓ²(ℤ × ℤ, ℂ) where
  toFun u := ⟨fun x => u (e x),
    memℓp_gen (e.summable_iff.mpr ((lp.memℓp u).summable (by norm_num)))⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.tsum_eq (fun x => ‖u x‖ ^ (2 : ℝ≥0∞).toReal)

private theorem inner_reindex (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (u w : ℓ²(ℤ × ℤ, ℂ)) :
    ⟪reindex e u, w⟫_ℂ = ⟪u, reindex e.symm w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    ∑' x, ⟪u (e x), w x⟫_ℂ = ∑' x, ⟪u (e x), w (e.symm (e x))⟫_ℂ := by simp
    _ = ∑' x, ⟪u x, w (e.symm x)⟫_ℂ := e.tsum_eq (fun x => ⟪u x, w (e.symm x)⟫_ℂ)

private theorem isSelfAdjoint_reindex_add_symm (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    IsSelfAdjoint ((reindex e).toContinuousLinearMap + (reindex e.symm).toContinuousLinearMap) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  change ⟪reindex e u + reindex e.symm u, w⟫_ℂ = ⟪u, reindex e w + reindex e.symm w⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_reindex, inner_reindex, Equiv.symm_symm, add_comm]

private theorem potential_bounded_ae {h : ℝ} (hh : 0 < h) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)), ∀ x, |v x| ≤ h := by
  let μ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)
  let : IsProbabilityMeasure μ := by
    apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite <;> rw [Real.volume_Icc]
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    · exact ENNReal.ofReal_ne_top
  rw [ae_all_iff]
  intro x
  have hmem : ∀ᵐ t ∂μ, t ∈ Set.Icc (-h) h := ProbabilityTheory.ae_cond_mem measurableSet_Icc
  have hEval := measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ => μ) x
  filter_upwards [hEval.quasiMeasurePreserving.ae hmem] with v hv
  exact abs_le.mpr hv

open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator in
/-- **Almost-sure existence of the planar Anderson operator.** Let $h>0$ and sample the
values $V_{i,j}$ independently and uniformly in $[-h,h]$. For almost every configuration $V$,
there is a bounded self-adjoint operator $H$ on $\ell^2(\mathbb Z^2;\mathbb C)$ with

$$
(Hu)_{i,j}=u_{i+1,j}+u_{i-1,j}+u_{i,j+1}+u_{i,j-1}+V_{i,j}u_{i,j}
$$

for every $u$ and every site $(i,j)$. This assertion specifies the operator, not its spectrum.

Source: OpenAI, [square-lattice Anderson model, bounded realization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/PlanarAnderson/Spectrum.lean#L179-L208),
the existence and self-adjointness part of the
[Comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarAndersonSpectrum.lean#L11-L28).

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source. -/
public theorem anderson_operator_exists_ae {h : ℝ} (hh : 0 < h) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
      ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)),
      ∃ H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ), IsSelfAdjoint H ∧
        ∀ (u : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ),
          (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
            u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x := by
  filter_upwards [potential_bounded_ae hh] with v hv
  let e₁ := Equiv.addRight ((1, 0) : ℤ × ℤ)
  let e₂ := Equiv.addRight ((0, 1) : ℤ × ℤ)
  have hnorm : ∃ C, ∀ x, ‖(v x : ℂ)‖ ≤ C :=
    ⟨h, fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv x⟩
  let D := diagonalCLM (fun x => (v x : ℂ)) hnorm
  refine ⟨((reindex e₁).toContinuousLinearMap + (reindex e₁.symm).toContinuousLinearMap) +
    ((reindex e₂).toContinuousLinearMap + (reindex e₂.symm).toContinuousLinearMap) + D, ?_, ?_⟩
  · exact ((isSelfAdjoint_reindex_add_symm e₁).add (isSelfAdjoint_reindex_add_symm e₂)).add
      ((isSelfAdjoint_diagonalCLM_iff _ hnorm).mpr (fun x => by simp))
  · intro u x
    simp only [add_apply, lp.coeFn_add, Pi.add_apply]
    change u (x + ((1, 0) : ℤ × ℤ)) + u (x - ((1, 0) : ℤ × ℤ)) +
      (u (x + ((0, 1) : ℤ × ℤ)) + u (x - ((0, 1) : ℤ × ℤ))) +
      diagonalCLM (fun x => (v x : ℂ)) hnorm u x = _
    simp only [diagonalCLM_apply, Prod.add_def, Prod.sub_def, add_zero, sub_zero, add_assoc]

end Domains.Physics.QuantumMechanics.PlanarAndersonOperator
