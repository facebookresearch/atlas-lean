/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Extending a derivation to a simple separable extension

The ambient extension may be inseparable, and the base field may have positive characteristic.
-/

open IntermediateField Polynomial

namespace Differential

/-- Let $L/K$ be a finite field extension of arbitrary characteristic, $D$ a derivation of $K$,
and $\alpha \in L$ separable over $K$ with minimal polynomial $m$. Then $m'(\alpha) \ne 0$ and
exactly one derivation of $K(\alpha)$ restricts to $D$. For every such extension $\widetilde D$
and every $f \in K[X]$,

$$
\widetilde D(f(\alpha)) = f^D(\alpha) - f'(\alpha) \frac{m^D(\alpha)}{m'(\alpha)},
$$

where $f^D$ applies $D$ to the coefficients and $f'$ is the formal derivative.

Source: [K. Conrad, *Separability II* (PDF of 21 March 2025, Appendix B, Theorem B.8 and
(B.1)–(B.4), pp. 11–12)][conrad2025separabilityII] (not read; unverified). -/
public theorem existsUnique_adjoinSimple_of_isSeparable {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Differential K] {α : L} (hα : IsSeparable K α) :
    let m := minpoly K α
    let x := AdjoinSimple.gen K α
    aeval α (derivative m) ≠ 0 ∧
      (∃! _D : Differential K⟮α⟯, DifferentialAlgebra K K⟮α⟯) ∧
      ∀ [Differential K⟮α⟯] [DifferentialAlgebra K K⟮α⟯] (f : K[X]),
        (aeval x f)′ = aeval x (mapCoeffs f) -
          aeval x (derivative f) * (aeval x (mapCoeffs m) / aeval x (derivative m)) := by
  intro m x
  have hroot : aeval x m = 0 := aeval_gen_minpoly K α
  have hne : aeval x (derivative m) ≠ 0 := Separable.aeval_derivative_ne_zero hα hroot
  have formula [Differential K⟮α⟯] [DifferentialAlgebra K K⟮α⟯] (f : K[X]) :
      (aeval x f)′ = aeval x (mapCoeffs f) -
        aeval x (derivative f) * (aeval x (mapCoeffs m) / aeval x (derivative m)) := by
    have hm := deriv_aeval_eq x m
    rw [hroot, map_zero] at hm
    have hx : x′ = -(aeval x (mapCoeffs m) / aeval x (derivative m)) := by
      rw [← neg_div, eq_div_iff hne, mul_comm]
      exact eq_neg_of_add_eq_zero_right hm.symm
    rw [deriv_aeval_eq, hx, mul_neg, sub_eq_add_neg]
  refine ⟨Separable.aeval_derivative_ne_zero hα (minpoly.aeval K α), ?_, @formula⟩
  let ev := (aeval x : K[X] →ₐ[K] K⟮α⟯).toRingHom.toIntAlgHom
  have hsurj : Function.Surjective ev := by
    intro y
    obtain ⟨f, hf⟩ := (adjoin.powerBasis (IsAlgebraic.of_finite K α).isIntegral).exists_eq_aeval' y
    exact ⟨f, hf.symm⟩
  obtain ⟨v, hv⟩ := hsurj (-(aeval x (mapCoeffs m) / aeval x (derivative m)))
  change aeval x v = _ at hv
  have hm : aeval x (implicitDeriv v m) = 0 := by
    simp only [implicitDeriv, add_apply, smul_apply, Derivation.restrictScalars_apply,
      derivative'_apply, smul_eq_mul, map_add, map_mul, hv, neg_mul, div_mul_cancel₀ _ hne,
      add_neg_cancel]
  have hker : ∀ f, ev f = 0 → ev (implicitDeriv v f) = 0 := by
    intro f hf
    have hdvd : m ∣ f := by
      rw [show m = minpoly K x from (minpoly_gen K α).symm]
      exact minpoly.dvd K x hf
    obtain ⟨q, rfl⟩ := hdvd
    change aeval x (implicitDeriv v (m * q)) = 0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hroot, hm,
      zero_mul, mul_zero, add_zero]
  let D : Differential K⟮α⟯ := ⟨Derivation.liftOfSurjective hsurj hker⟩
  have hD : DifferentialAlgebra K K⟮α⟯ := by
    constructor
    intro a
    change Derivation.liftOfSurjective hsurj hker (algebraMap K K⟮α⟯ a) = _
    simpa [ev] using Derivation.liftOfSurjective_apply hsurj hker (C a)
  refine ⟨D, hD, fun D' hD' ↦ Differential.ext (Derivation.ext fun y ↦ ?_)⟩
  obtain ⟨f, rfl⟩ := hsurj y
  exact (@formula D' hD' f).trans (@formula D hD f).symm

end Differential
