/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Constructions.SumProd
public import MathlibExt.Analysis.Convex.EllPosition.Pisier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Pisier's bound on the Gaussian projection in `L²`

This file extends `DualGauges.abs_gaussPair_eval_le` from trigonometric polynomials to all
square-integrable functions, by continuity of both sides on `L²(γ; E) × L²(γ; E)` and density
of trigonometric polynomials (`dense_range_toL2`).

## References

* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. 115
  (1982).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- `gaussCoef` only depends on the almost-everywhere class of the function. -/
theorem gaussCoef_congr {F G : E → E} (h : F =ᵐ[stdGaussian E] G) (i k : Fin (finrank ℝ E)) :
    gaussCoef F i k = gaussCoef G i k :=
  integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

omit [BorelSpace E] in
/-- `gaussPair` only depends on the almost-everywhere classes of the functions. -/
theorem gaussPair_congr {ψ ψ' F F' : E → E} (hψ : ψ =ᵐ[stdGaussian E] ψ')
    (hF : F =ᵐ[stdGaussian E] F') : gaussPair ψ F = gaussPair ψ' F' := by
  simp only [gaussPair, gaussCoef_congr hψ, gaussCoef_congr hF]

/-- `y ↦ ⟪y, eᵢ⟫ eₖ` is square-integrable against the standard Gaussian measure. -/
theorem memLp_coordVec (i k : Fin (finrank ℝ E)) :
    MemLp (fun y : E ↦ ⟪y, stdOrthonormalBasis ℝ E i⟫ • stdOrthonormalBasis ℝ E k) 2
      (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).of_le (by fun_prop)
    (ae_of_all _ fun y ↦ by
      rw [norm_smul, (stdOrthonormalBasis ℝ E).orthonormal.1 k, mul_one, Real.norm_eq_abs, id]
      calc |⟪y, stdOrthonormalBasis ℝ E i⟫| ≤ ‖y‖ * ‖stdOrthonormalBasis ℝ E i‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖y‖ := by rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one])

/-- For `F ∈ L²(γ; E)`, `gaussCoef F i k` is the `L²` inner product of `y ↦ ⟪y, eᵢ⟫ eₖ` with `F`. -/
theorem gaussCoef_eq_inner (F : Lp E 2 (stdGaussian E)) (i k : Fin (finrank ℝ E)) :
    gaussCoef (F : E → E) i k = ⟪(memLp_coordVec i k).toLp _, F⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold gaussCoef
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_coordVec (E := E) i k)] with y hy
  rw [hy, real_inner_smul_left]

/-- `(ψ, F) ↦ gaussPair ψ F` is continuous on `L²(γ; E) × L²(γ; E)`. -/
theorem continuous_gaussPair :
    Continuous fun p : Lp E 2 (stdGaussian E) × Lp E 2 (stdGaussian E) ↦
      gaussPair (p.1 : E → E) (p.2 : E → E) := by
  simp_rw [gaussPair, gaussCoef_eq_inner]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
    (continuous_const.inner continuous_fst).mul (continuous_const.inner continuous_snd)

omit [BorelSpace E] in
/-- The norm of `F ∈ L²(γ; E)` is `(∫ ‖F x‖² dγ)^{1/2}`. -/
theorem norm_Lp_eq_sqrt (F : Lp E 2 (stdGaussian E)) :
    ‖F‖ = √(∫ x, ‖F x‖ ^ 2 ∂(stdGaussian E)) := by
  have h : (⟪F, F⟫ : ℝ) = ∫ x, ⟪F x, F x⟫ ∂(stdGaussian E) := MeasureTheory.L2.inner_def F F
  simp only [real_inner_self_eq_norm_sq] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

section Phi

variable {Φ : E → ℝ} (hc : Continuous Φ) (hnn : ∀ x, 0 ≤ Φ x)
  (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x, Φ x ≤ C * ‖x‖)
include hc hnn hle hC

omit [BorelSpace E] hC in
/-- If `0 ≤ Φ ≤ C ‖·‖` is continuous and `F` is square-integrable, then `x ↦ Φ (F x)²` is
integrable. -/
theorem integrable_comp_sq_of_memLp {F : E → E} (hF : MemLp F 2 (stdGaussian E)) :
    Integrable (fun x ↦ Φ (F x) ^ 2) (stdGaussian E) := by
  have hint := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  refine (hint.const_mul (C ^ 2)).mono' ((hc.comp_aestronglyMeasurable
    hF.aestronglyMeasurable).pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (hnn _) (hle _) 2

omit [BorelSpace E] in
include hadd in
/-- For subadditive `0 ≤ Φ ≤ C ‖·‖`, `‖Φ ∘ F‖₂ ≤ ‖Φ ∘ G‖₂ + C ‖F - G‖`. -/
theorem sqrt_integral_comp_sq_le (F G : Lp E 2 (stdGaussian E)) :
    √(∫ x, Φ (F x) ^ 2 ∂(stdGaussian E)) ≤
      √(∫ x, Φ (G x) ^ 2 ∂(stdGaussian E)) + C * ‖F - G‖ := by
  have hFG : √(∫ x, Φ ((F - G) x) ^ 2 ∂(stdGaussian E)) ≤ C * ‖F - G‖ := by
    rw [norm_Lp_eq_sqrt, show C * √(∫ x, ‖(F - G) x‖ ^ 2 ∂(stdGaussian E)) =
      √(∫ x, C ^ 2 * ‖(F - G) x‖ ^ 2 ∂(stdGaussian E)) by
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]]
    refine Real.sqrt_le_sqrt (integral_mono
      (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp _)) ?_ fun x ↦ ?_)
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (F - G)).aestronglyMeasurable).1
        (Lp.memLp _)).const_mul _
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (hnn _) (hle _) 2
  refine (sqrt_integral_sq_le_add (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp G))
    (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp (F - G)))
    (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp F)) ?_).trans
    (add_le_add (le_refl _) hFG)
  filter_upwards [Lp.coeFn_sub F G] with x hx
  rw [abs_of_nonneg (hnn _), abs_of_nonneg (hnn _), abs_of_nonneg (hnn _)]
  calc Φ (F x) = Φ (G x + (F x - G x)) := by rw [add_sub_cancel]
    _ ≤ Φ (G x) + Φ ((F x - G x)) := hadd _ _
    _ = Φ (G x) + Φ ((F - G) x) := by rw [hx, Pi.sub_apply]

omit [BorelSpace E] in
include hadd in
/-- For subadditive continuous `0 ≤ Φ ≤ C ‖·‖`, `F ↦ ‖Φ ∘ F‖₂` is continuous on `L²(γ; E)`. -/
theorem continuous_sqrt_integral_comp_sq :
    Continuous fun F : Lp E 2 (stdGaussian E) ↦ √(∫ x, Φ (F x) ^ 2 ∂(stdGaussian E)) := by
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun F G ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC, abs_le]
  have h1 := sqrt_integral_comp_sq_le hc hnn hadd hC hle F G
  have h2 := sqrt_integral_comp_sq_le hc hnn hadd hC hle G F
  rw [norm_sub_rev] at h2
  constructor <;> linarith

end Phi

namespace DualGauges

variable (D : DualGauges E)

/-- **Pisier's bound on the Gaussian projection.** If `N x ≤ ‖S x‖ ≤ d N x` for a linear
isomorphism `S`, then for `0 < r ≤ 1` and all `ψ, F ∈ L²(γ; E)`,
`gaussPair ψ F ≤ d ^ ((4 / π) arctan r) / r · ‖H ∘ ψ‖₂ ‖N ∘ F‖₂`. -/
theorem gaussPair_le (S : E ≃L[ℝ] E) {d : ℝ} (hd : 1 ≤ d)
    (hS1 : ∀ x, D.N x ≤ ‖S x‖) (hS2 : ∀ x, ‖S x‖ ≤ d * D.N x) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {ψ F : E → E} (hψ : MemLp ψ 2 (stdGaussian E))
    (hF : MemLp F 2 (stdGaussian E)) :
    gaussPair ψ F ≤ d ^ (4 / Real.pi * Real.arctan r) / r *
      (√(∫ x, D.H (ψ x) ^ 2 ∂(stdGaussian E)) * √(∫ x, D.N (F x) ^ 2 ∂(stdGaussian E))) := by
  set κ := d ^ (4 / Real.pi * Real.arctan r) / r
  obtain ⟨CN, hCN, hleN⟩ := D.N_le
  obtain ⟨CH, hCH, hleH⟩ := D.H_le
  have hcN := continuous_sqrt_integral_comp_sq D.N_cont D.N_nonneg D.N_add hCN hleN
  have hcH := continuous_sqrt_integral_comp_sq D.H_cont D.H_nonneg D.H_add hCH hleH
  set P : Set (Lp E 2 (stdGaussian E) × Lp E 2 (stdGaussian E)) :=
    {p | gaussPair (p.1 : E → E) (p.2 : E → E) ≤
      κ * (√(∫ x, D.H (p.1 x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, D.N (p.2 x) ^ 2 ∂(stdGaussian E)))} with hP
  have hclosed : IsClosed P :=
    isClosed_le continuous_gaussPair
      (continuous_const.mul ((hcH.comp continuous_fst).mul (hcN.comp continuous_snd)))
  have hsub : range (TrigPoly.toL2 (E := E)) ×ˢ range (TrigPoly.toL2 (E := E)) ⊆ P := by
    rintro ⟨_, _⟩ ⟨⟨ψ', rfl⟩, ⟨G', rfl⟩⟩
    have e1 : ((TrigPoly.toL2 ψ' : Lp E 2 (stdGaussian E)) : E → E) =ᵐ[stdGaussian E]
        ψ'.eval := MemLp.coeFn_toLp _
    have e2 : ((TrigPoly.toL2 G' : Lp E 2 (stdGaussian E)) : E → E) =ᵐ[stdGaussian E]
        G'.eval := MemLp.coeFn_toLp _
    have i1 : ∫ x, D.H ((TrigPoly.toL2 ψ' : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
        ∫ x, D.H (ψ'.eval x) ^ 2 ∂(stdGaussian E) :=
      integral_congr_ae (e1.mono fun x hx ↦ by simp only [hx])
    have i2 : ∫ x, D.N ((TrigPoly.toL2 G' : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
        ∫ x, D.N (G'.eval x) ^ 2 ∂(stdGaussian E) :=
      integral_congr_ae (e2.mono fun x hx ↦ by simp only [hx])
    change gaussPair _ _ ≤ κ * (√(∫ x, D.H ((TrigPoly.toL2 ψ' : Lp E 2 (stdGaussian E)) x) ^ 2
      ∂(stdGaussian E)) * √(∫ x, D.N ((TrigPoly.toL2 G' : Lp E 2 (stdGaussian E)) x) ^ 2
        ∂(stdGaussian E)))
    rw [gaussPair_congr e1 e2, i1, i2]
    exact (le_abs_self _).trans (D.abs_gaussPair_eval_le S hd hS1 hS2 hr0 hr1 ψ' G')
  have hdense : Dense (range (TrigPoly.toL2 (E := E)) ×ˢ range (TrigPoly.toL2 (E := E))) :=
    dense_range_toL2.prod dense_range_toL2
  have hall : ∀ p, p ∈ P := fun p ↦
    hclosed.closure_subset_iff.2 hsub (hdense.closure_eq ▸ mem_univ p)
  have h := hall (hψ.toLp ψ, hF.toLp F)
  simp only [hP, Set.mem_ofPred_eq] at h
  have i1 : ∫ x, D.H ((hψ.toLp ψ : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
      ∫ x, D.H (ψ x) ^ 2 ∂(stdGaussian E) :=
    integral_congr_ae ((MemLp.coeFn_toLp hψ).mono fun x hx ↦ by simp only [hx])
  have i2 : ∫ x, D.N ((hF.toLp F : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
      ∫ x, D.N (F x) ^ 2 ∂(stdGaussian E) :=
    integral_congr_ae ((MemLp.coeFn_toLp hF).mono fun x hx ↦ by simp only [hx])
  rw [gaussPair_congr (MemLp.coeFn_toLp hψ) (MemLp.coeFn_toLp hF), i1, i2] at h
  exact h

end DualGauges

end MathlibExt.ConvexGeometry
