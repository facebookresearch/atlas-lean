/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.PeterssonPairing
public import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSet
public import MathlibExt.NumberTheory.ModularForms.FundamentalDomainExactVolume

/-!
# The Petersson pairing as an integral over a fundamental set

For cusp forms `f, g` of weight `k` on `Γ₀(N)`, the Petersson pairing `CuspForm.petersson f g` is
the integral of `conj f · g · yᵏ` over the fundamental set `gammaFundamentalSet (Γ₀(N))`
(`CuspForm.petersson_eq_integral_gammaFundamentalSet`).
-/

@[expose] public section

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace CuspForm

variable {N : ℕ} {k : ℤ}

-- The pointwise helpers below are private. They bound and integrate the pointwise product
-- `UpperHalfPlane.petersson k f g` over sets of finite volume; main's private helpers in
-- `PeterssonPairing` treat the coset sum `peterssonIntegrand` on the standard domain only.

-- `-1 ∈ Γ₀(N)`.
private lemma neg_one_mem_Gamma0 (N : ℕ) : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp

-- The fundamental set of `Γ₀(N)` has finite hyperbolic volume: the `Γ₀(N)` case of
-- `GammaFundamentalSet.volume_gammaFundamentalSet_lt_top`.
lemma volume_gammaFundamentalSet_ne_top [NeZero N] :
    volume (gammaFundamentalSet (CongruenceSubgroup.Gamma0 N)) ≠ ⊤ := by
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)
  unfold gammaFundamentalSet
  refine ne_top_of_le_ne_top ?_ (measure_iUnion_fintype_le volume _)
  refine ENNReal.sum_ne_top.2 fun q _ => ?_
  rw [measure_smul]
  exact ModularGroup.volume_fd_lt_top.ne

-- The pointwise Petersson product of two cusp forms on `Γ₀(N)` is bounded.
private lemma exists_norm_petersson_le [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    ∃ C, ∀ τ, ‖UpperHalfPlane.petersson k f g τ‖ ≤ C :=
  CuspFormClass.petersson_bounded_left k (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f g

-- It is continuous.
private lemma continuous_petersson (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    Continuous (UpperHalfPlane.petersson k f g) :=
  UpperHalfPlane.petersson_continuous k f.holo'.continuous g.holo'.continuous

-- It is integrable on any set of finite volume.
private lemma integrableOn_petersson [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    {s : Set ℍ} (hs : volume s ≠ ⊤) : IntegrableOn (UpperHalfPlane.petersson k f g) s := by
  obtain ⟨C, hC⟩ := exists_norm_petersson_le f g
  exact Measure.integrableOn_of_bounded hs (continuous_petersson f g).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

/-- **The Petersson pairing as an integral over a fundamental set.** For cusp forms `f, g` of
weight `k` on `Γ₀(N)`, `N ≥ 1`, the function `τ ↦ conj (f τ) · g τ · (Im τ)ᵏ`
(`UpperHalfPlane.petersson k f g`) is integrable on the fundamental set
`D = ⋃_{q ∈ SL₂(ℤ)/Γ₀(N)} q⁻¹ · 𝒟` of `Γ₀(N)` (`gammaFundamentalSet`), and the Petersson pairing,
defined as the integral over the standard fundamental domain `𝒟` of the sum over the cosets, is
$$\langle f, g \rangle = \int_D \overline{f(\tau)}\, g(\tau)\, (\operatorname{Im}\tau)^k
  \, d\mu(\tau).$$
In particular the integral `∫_D f ḡ yᵏ` of Rankin's unfolding identity is `petersson g f`.

The summand of the coset `q` is `petersson k f g (q⁻¹ τ)` (`UpperHalfPlane.petersson_slash_SL`),
and the integral over `D` is the sum over the cosets of the integrals over `q⁻¹ · 𝒟`
(`integral_gammaFundamentalSet_eq_finsum_integral_fd`). Integrability holds because the product
is bounded (`CuspFormClass.petersson_bounded_left`) and `D` has finite volume.

Source: worked out here from the definitions. -/
theorem petersson_eq_integral_gammaFundamentalSet [NeZero N]
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    IntegrableOn (UpperHalfPlane.petersson k f g)
      (gammaFundamentalSet (CongruenceSubgroup.Gamma0 N)) ∧
    petersson f g = ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
      UpperHalfPlane.petersson k f g τ := by
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)
  have hI := integrableOn_petersson f g (volume_gammaFundamentalSet_ne_top (N := N))
  refine ⟨hI, ?_⟩
  rw [integral_gammaFundamentalSet_eq_finsum_integral_fd (neg_one_mem_Gamma0 N) _ hI,
    finsum_eq_sum_of_fintype, petersson_def]
  have hsum : peterssonIntegrand f g = fun τ => ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
      UpperHalfPlane.petersson k f g ((Quotient.out q)⁻¹ • τ) := by
    funext τ
    rw [peterssonIntegrand, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact UpperHalfPlane.petersson_slash_SL k f g _ τ
  rw [hsum, integral_finsetSum]
  intro q _
  have hc : Continuous fun τ : ℍ => UpperHalfPlane.petersson k f g ((Quotient.out q)⁻¹ • τ) :=
    (continuous_petersson f g).comp (continuous_const_smul _)
  obtain ⟨C, hC⟩ := exists_norm_petersson_le f g
  exact (Measure.integrableOn_of_bounded ModularGroup.volume_fd_lt_top.ne hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => hC _)).integrable

-- The integral of the Petersson product over the fundamental set.
lemma petersson_eq_integral [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    petersson f g = ∫ τ in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
      UpperHalfPlane.petersson k f g τ :=
  (petersson_eq_integral_gammaFundamentalSet f g).2

end CuspForm
