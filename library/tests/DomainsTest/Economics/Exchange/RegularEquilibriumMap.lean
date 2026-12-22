/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Exchange.RegularEquilibriumMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for regular equilibrium maps

The demand function `(y / p ⬝ᵥ p) • p` is smooth on the nonzero prices of `ℝ^K_+` and nonnegative
wealths, homogeneous of degree `0` and satisfies Walras' law. When every individual has it,
excess demand is `Z(p, e) = (p ⬝ᵥ W / p ⬝ᵥ p) • p - W` for the total endowment `W`, which vanishes
at `p = W / ‖W‖` (Euclidean norm), and the price derivative of `Z` restricted to the tangent space
at that price is multiplication by `‖W‖`. So `e ↦ W / ‖W‖` is a regular equilibrium map near any
endowment profile with a strictly positive total endowment, and `IsRegularEquilibriumMap` is not
empty.

Source: P.-A. Chiappori, I. Ekeland, F. Kübler and H. M. Polemarchakis, *Testable implications
of general equilibrium theory: a differentiable approach*, Journal of Mathematical Economics 40
(2004), Definition 1. The example is derived here.
-/

namespace DomainsTest.Economics.Exchange.RegularEquilibriumMap

open scoped ContDiff Topology
open MathlibExt.Economics.EquilibriumManifold
open MathlibExt.Economics.SecondWelfareTheorem (consumptionSet)

variable {ι I : Type*} [Fintype ι] [Fintype I]

-- The demand `(y / p ⬝ᵥ p) • p`.
noncomputable def proportionalDemand (ι : Type*) [Fintype ι] : (ι → ℝ) → ℝ → ι → ℝ :=
  fun p y => (y / (p ⬝ᵥ p)) • p

-- The total endowment `W = ∑ n, e n`.
def total (e : I → ι → ℝ) : ι → ℝ :=
  ∑ n, e n

-- The normalized total endowment `W / ‖W‖`.
noncomputable def normalizedTotal (e : I → ι → ℝ) : ι → ℝ :=
  (Real.sqrt (total e ⬝ᵥ total e))⁻¹ • total e

private theorem dotProduct_self_ne_zero {p : ι → ℝ} (hp : p ≠ 0) : p ⬝ᵥ p ≠ 0 :=
  fun h => hp (dotProduct_self_eq_zero.mp h)

private theorem dotProduct_self_nonneg' (p : ι → ℝ) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)

private theorem contDiff_dotProduct_self :
    ContDiff ℝ ∞ (fun p : ι → ℝ => p ⬝ᵥ p) := by
  unfold dotProduct
  exact ContDiff.sum fun i _ =>
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.mul
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff

theorem isDemandFunction_proportionalDemand : IsDemandFunction (proportionalDemand ι) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfst : ContDiff ℝ ∞ (fun q : (ι → ℝ) × ℝ => q.1) := contDiff_fst
    have hden : ContDiffOn ℝ ∞ (fun q : (ι → ℝ) × ℝ => q.1 ⬝ᵥ q.1) (priceCone ι ×ˢ Set.Ici 0) :=
      (contDiff_dotProduct_self.comp hfst).contDiffOn
    have hquot := contDiff_snd.contDiffOn.div hden fun q hq =>
      dotProduct_self_ne_zero (Set.mem_prod.mp hq).1.2
    exact hquot.smul hfst.contDiffOn
  · intro p hp y _ t ht
    have hpp := dotProduct_self_ne_zero hp.2
    have htt : t ≠ 0 := ht.ne'
    simp only [proportionalDemand, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  · intro p hp y _
    have hpp := dotProduct_self_ne_zero hp.2
    simp only [proportionalDemand, dotProduct_smul, smul_eq_mul]
    field_simp

-- Excess demand of the proportional demands, in closed form.
private theorem excessDemand_proportionalDemand (p : ι → ℝ) (e : I → ι → ℝ) :
    excessDemand (fun _ => proportionalDemand ι) p e =
      ((p ⬝ᵥ total e) * (p ⬝ᵥ p)⁻¹) • p - total e := by
  simp only [excessDemand, proportionalDemand, total, Finset.sum_sub_distrib, ← Finset.sum_smul,
    dotProduct_sum, Finset.sum_mul, div_eq_mul_inv]

private theorem sqrt_pos_of_ne_zero {W : ι → ℝ} (hW : W ≠ 0) : 0 < Real.sqrt (W ⬝ᵥ W) :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (dotProduct_self_nonneg' W) (dotProduct_self_ne_zero hW).symm)

private theorem normalizedTotal_dotProduct_self {e : I → ι → ℝ} (hW : total e ≠ 0) :
    normalizedTotal e ⬝ᵥ normalizedTotal e = 1 := by
  have hpos := sqrt_pos_of_ne_zero hW
  have hsq := Real.mul_self_sqrt (dotProduct_self_nonneg' (total e))
  simp only [normalizedTotal, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  set s := Real.sqrt (total e ⬝ᵥ total e)
  rw [← hsq]
  field_simp

private theorem normalizedTotal_dotProduct_total {e : I → ι → ℝ} (hW : total e ≠ 0) :
    normalizedTotal e ⬝ᵥ total e = Real.sqrt (total e ⬝ᵥ total e) := by
  have hpos := sqrt_pos_of_ne_zero hW
  have hsq := Real.mul_self_sqrt (dotProduct_self_nonneg' (total e))
  simp only [normalizedTotal, smul_dotProduct, smul_eq_mul]
  set s := Real.sqrt (total e ⬝ᵥ total e)
  rw [← hsq]
  field_simp

-- The endowment profiles with a strictly positive total endowment.
def positiveTotal (I ι : Type*) [Fintype I] : Set (I → ι → ℝ) :=
  {e | e ∈ endowmentProfiles I ι ∧ ∀ i, 0 < total e i}

private theorem isOpen_pos : IsOpen {p : ι → ℝ | ∀ i, 0 < p i} := by
  have h : {p : ι → ℝ | ∀ i, 0 < p i} = Set.pi Set.univ fun _ => Set.Ioi 0 := by
    ext p
    simp
  rw [h]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi

private theorem contDiff_total : ContDiff ℝ ∞ (total : (I → ι → ℝ) → ι → ℝ) := by
  unfold total
  exact ContDiff.sum fun n _ => (ContinuousLinearMap.proj n : (I → ι → ℝ) →L[ℝ] ι → ℝ).contDiff

omit [Fintype ι] in
private theorem total_ne_zero [Nonempty ι] {e : I → ι → ℝ} (he : e ∈ positiveTotal I ι) :
    total e ≠ 0 := by
  intro h
  have hi := he.2 (Classical.arbitrary ι)
  rw [h] at hi
  exact lt_irrefl _ hi

private theorem normalizedTotal_pos [Nonempty ι] {e : I → ι → ℝ} (he : e ∈ positiveTotal I ι)
    (i : ι) : 0 < normalizedTotal e i := by
  have hs := sqrt_pos_of_ne_zero (total_ne_zero he)
  simp only [normalizedTotal, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hs) (he.2 i)

private theorem normalizedTotal_mem [Nonempty ι] {e : I → ι → ℝ} (he : e ∈ positiveTotal I ι) :
    normalizedTotal e ∈ normalizedPrices ι :=
  ⟨fun i => (normalizedTotal_pos he i).le, normalizedTotal_dotProduct_self (total_ne_zero he)⟩

private theorem excessDemand_normalizedTotal {e : I → ι → ℝ} (hW : total e ≠ 0) :
    excessDemand (fun _ => proportionalDemand ι) (normalizedTotal e) e = 0 := by
  have hs := (sqrt_pos_of_ne_zero hW).ne'
  rw [excessDemand_proportionalDemand, normalizedTotal_dotProduct_self hW,
    normalizedTotal_dotProduct_total hW, inv_one, mul_one, normalizedTotal, smul_smul,
    mul_inv_cancel₀ hs, one_smul, sub_self]

-- The derivative of `q ↦ q ⬝ᵥ q`.
private theorem hasFDerivAt_dotProduct_self (p : ι → ℝ) :
    ∃ D : (ι → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun q : ι → ℝ => q ⬝ᵥ q) D p ∧
      ∀ v, D v = 2 * (v ⬝ᵥ p) := by
  refine ⟨∑ i, (p i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) +
    p i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)), ?_, ?_⟩
  · have h := HasFDerivAt.sum (u := Finset.univ) (x := p) fun i _ =>
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.mul
        (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt
    convert h using 1
    · ext q
      simp [dotProduct]
    · rfl
  · intro v
    simp only [dotProduct, Finset.mul_sum]
    simp
    apply Finset.sum_congr rfl
    intro i _
    ring

-- The tangent space at a nonzero price has dimension `K - 1`.
private theorem finrank_priceTangent {p : ι → ℝ} (hp : p ≠ 0) :
    Module.finrank ℝ (priceTangent p) = Fintype.card ι - 1 := by
  have hpp := dotProduct_self_ne_zero hp
  have hsurj : LinearMap.range (Real.dotL p).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨(t / (p ⬝ᵥ p)) • p, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, Real.dotL_apply, smul_dotProduct, smul_eq_mul]
    field_simp
  have h := LinearMap.finrank_range_add_finrank_ker (Real.dotL p).toLinearMap
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  unfold priceTangent
  omega

theorem isRegularEquilibriumMap_normalizedTotal [Nonempty ι] {e₀ : I → ι → ℝ}
    (he₀ : e₀ ∈ positiveTotal I ι) :
    IsRegularEquilibriumMap (normalizedTotal e₀) e₀ (normalizedPrices ι ×ˢ positiveTotal I ι)
      normalizedTotal := by
  have hsnd : Prod.snd '' (normalizedPrices ι ×ˢ positiveTotal I ι) = positiveTotal I ι :=
    Set.snd_image_prod ⟨_, normalizedTotal_mem he₀⟩ _
  refine ⟨Set.prod_mono subset_rfl fun e he => he.1, ?_, ?_, fun _ => proportionalDemand ι,
    fun _ => isDemandFunction_proportionalDemand, ?_, ?_⟩
  · -- a neighborhood of `(p₀, e₀)` in `S^{K-1}_+ × ℝ^{KN}_+`
    have hV : IsOpen {e : I → ι → ℝ | ∀ i, 0 < total e i} :=
      isOpen_pos.preimage contDiff_total.continuous
    refine mem_nhdsWithin.mpr ⟨Set.univ ×ˢ {e | ∀ i, 0 < total e i}, isOpen_univ.prod hV,
      ⟨trivial, he₀.2⟩, ?_⟩
    rintro q ⟨⟨-, hq⟩, hq₁, hq₂⟩
    exact ⟨hq₁, hq₂, hq⟩
  · -- smoothness of `π`
    rw [hsnd]
    have hW := contDiff_total (I := I) (ι := ι)
    have hdot := (contDiff_dotProduct_self.comp hW).contDiffOn (s := positiveTotal I ι)
    have hsqrt := hdot.sqrt fun e he => dotProduct_self_ne_zero (total_ne_zero he)
    have hinv := hsqrt.inv fun e he => (sqrt_pos_of_ne_zero (total_ne_zero he)).ne'
    exact hinv.smul hW.contDiffOn
  · exact ⟨normalizedTotal_mem he₀, he₀.1, excessDemand_normalizedTotal (total_ne_zero he₀)⟩
  · rw [hsnd]
    intro e he
    have hWne := total_ne_zero he
    refine ⟨⟨normalizedTotal_mem he, he⟩, excessDemand_normalizedTotal hWne, ?_⟩
    set p := normalizedTotal e with hp_def
    set W := total e with hW_def
    set s := Real.sqrt (W ⬝ᵥ W) with hs_def
    have hs : 0 < s := sqrt_pos_of_ne_zero hWne
    have hpp : p ⬝ᵥ p = 1 := normalizedTotal_dotProduct_self hWne
    have hpW : p ⬝ᵥ W = s := normalizedTotal_dotProduct_total hWne
    have hWp : W = s • p := by
      rw [hp_def, normalizedTotal, smul_smul, ← hs_def, mul_inv_cancel₀ hs.ne', one_smul]
    have hp0 : p ≠ 0 := fun h => by simp [h] at hpp
    -- the excess demand of the proportional demands, as a function of prices
    have hfun : (fun q => excessDemand (fun _ => proportionalDemand ι) q e) =
        fun q => ((q ⬝ᵥ W) * (q ⬝ᵥ q)⁻¹) • q - W := by
      funext q
      exact excessDemand_proportionalDemand q e
    obtain ⟨D2, hD2, hD2v⟩ := hasFDerivAt_dotProduct_self p
    have h1 := Real.hasFDerivAt_dotProduct W p
    have hpp' : p ⬝ᵥ p ≠ 0 := by rw [hpp]; exact one_ne_zero
    have h3 := HasFDerivAt.comp (f := fun q : ι → ℝ => q ⬝ᵥ q) p (hasFDerivAt_inv hpp') hD2
    have hg := h1.mul h3
    have hf : HasFDerivAt (fun q => ((q ⬝ᵥ W) * (q ⬝ᵥ q)⁻¹) • q - W)
        (((p ⬝ᵥ W) * (p ⬝ᵥ p)⁻¹) • ContinuousLinearMap.id ℝ (ι → ℝ) +
          ((p ⬝ᵥ W) • ((ContinuousLinearMap.toSpanSingleton ℝ (-((p ⬝ᵥ p) ^ 2)⁻¹)).comp D2) +
            (p ⬝ᵥ p)⁻¹ • Real.dotL W).smulRight p) p :=
      (hg.smul (hasFDerivAt_id p)).sub_const W
    -- the derivative within the nonzero prices is the derivative
    have hnhds : priceCone ι ∈ 𝓝 p := by
      refine Filter.mem_of_superset (isOpen_pos.mem_nhds (normalizedTotal_pos he)) ?_
      intro q hq
      exact ⟨fun i => (hq i).le, fun h0 => by
        have := hq (Classical.arbitrary ι)
        rw [h0] at this
        exact lt_irrefl _ this⟩
    rw [hfun, fderivWithin_of_mem_nhds hnhds, hf.fderiv]
    -- on the tangent space the derivative is multiplication by `s`
    have hL : ((((p ⬝ᵥ W) * (p ⬝ᵥ p)⁻¹) • ContinuousLinearMap.id ℝ (ι → ℝ) +
        ((p ⬝ᵥ W) • ((ContinuousLinearMap.toSpanSingleton ℝ (-((p ⬝ᵥ p) ^ 2)⁻¹)).comp D2) +
          (p ⬝ᵥ p)⁻¹ • Real.dotL W).smulRight p) : (ι → ℝ) →L[ℝ] ι → ℝ).toLinearMap ∘ₗ
        (priceTangent p).subtype = s • (priceTangent p).subtype := by
      ext v i
      have hv : (v : ι → ℝ) ⬝ᵥ p = 0 := by
        have h := v.2
        simpa [priceTangent] using h
      have hvW : (v : ι → ℝ) ⬝ᵥ W = 0 := by rw [hWp, dotProduct_smul, hv, smul_zero]
      simp [hD2v, hv, hvW, hpp, hpW]
    rw [hL, LinearMap.range_smul _ _ hs.ne', Submodule.range_subtype]
    exact finrank_priceTangent hp0

end DomainsTest.Economics.Exchange.RegularEquilibriumMap
