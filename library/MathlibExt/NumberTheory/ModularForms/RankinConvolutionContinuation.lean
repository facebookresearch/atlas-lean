/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionContinuationGamma1
public import MathlibExt.NumberTheory.ModularForms.PeterssonPositive

/-!
# Rankin's theorem on the convolution of two cusp forms on `Γ₀(N)`

For cusp forms `f, g` of weight `k ≥ 1` on `Γ₀(N)`, the Rankin `L`-function
`ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}` continues to `ℂ` with at most a simple pole at `s = 1`, of residue
`2π² (4π)^{k-1} φ(N) ⟨f, g⟩ / (N² (k-1)!)` (`MetaMathlibExt.rankin_convolution_continuation`). The
statements are the case `Γ₀(N)` of those of `RankinConvolutionContinuationGamma1`, through
`CuspForm.restrict` to `Γ₁(N)`.
-/

@[expose] public section

open UpperHalfPlane Filter MeasureTheory
open scoped MatrixGroups Real Topology

namespace MetaMathlibExt

variable {N : ℕ} {k : ℤ}

-- On `Re s > 1` the continuation is Rankin's `L`-function.
lemma rankinConvolutionCont_eq (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : 1 < s.re) :
    rankinConvolutionCont N f g s = LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
      LSeries (fun n => (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n))
        (s + k - 1) := by
  have h := RankinGamma1.rankinConvolutionCont_eq hN hk
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) f)
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hs
  simp only [CuspForm.coe_restrict] at h
  exact h

-- The pieces of the continuation are differentiable.
lemma differentiable_rankinEpsteinIntegral (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {d : ℕ} (hd : d ∣ N) :
    Differentiable ℂ (rankinEpsteinIntegral f g d) := by
  have h := RankinGamma1.differentiable_rankinEpsteinIntegral hN
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) f)
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hd
  simp only [CuspForm.coe_restrict] at h
  exact h

lemma analyticAt_rankinConvolutionCont (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (rankinConvolutionCont N f g) s := by
  have h := RankinGamma1.analyticAt_rankinConvolutionCont hN
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) f)
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hs
  simp only [CuspForm.coe_restrict] at h
  exact h

-- The residue of the continuation at `s = 1`.
lemma tendsto_sub_one_mul_rankinConvolutionCont (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    Tendsto (fun s => (s - 1) * rankinConvolutionCont N f g s) (𝓝[≠] 1)
      (𝓝 (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient / (N ^ 2 * ((k - 1).toNat).factorial) :
        ℝ) : ℂ) * rankinPetersson f g)) := by
  have h := RankinGamma1.tendsto_sub_one_mul_rankinConvolutionCont hN hk
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) f)
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g)
  simp only [CuspForm.coe_restrict] at h
  exact h

-- The continuation extends to an entire function exactly when `P = 0`.
lemma rankinConvolutionCont_entire_iff (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ 1 → G s = rankinConvolutionCont N f g s) ↔
      rankinPetersson f g = 0 := by
  have h := RankinGamma1.rankinConvolutionCont_entire_iff hN hk
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) f)
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g)
  simp only [CuspForm.coe_restrict] at h
  exact h

-- Rankin's theorem for cusp forms on `Γ₀(N)`: the case `Γ₀(N)` of
-- `RankinGamma1.rankin_convolution_continuation`, with `⟨f, g⟩ = CuspForm.petersson g f`, and for
-- `f ≠ 0` the residue at `s = 1` of `L_{f,f}` is positive (`CuspForm.petersson_self_pos`).
theorem rankin_convolution_continuation [NeZero N] (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    (∀ s : ℂ, 1 < s.re → rankinConvolutionCont N f g s =
      LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
        LSeries (fun n => (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n))
          (s + k - 1)) ∧
    (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (rankinConvolutionCont N f g) s) ∧
    Tendsto (fun s => (s - 1) * rankinConvolutionCont N f g s) (𝓝[≠] 1)
      (𝓝 (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient / (N ^ 2 * ((k - 1).toNat).factorial) :
        ℝ) : ℂ) * rankinPetersson f g)) ∧
    ((∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ 1 → G s = rankinConvolutionCont N f g s) ↔
      rankinPetersson f g = 0) ∧
    (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma s * Complex.Gamma (s + k - 1) *
        rankinConvolutionCont N f g s =
        (4 * (π : ℂ)) ^ (k - 1) / 2 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (d : ℂ) ^ (-s) * ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
            f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
              completedEpsteinZeta' ((N : ℂ) * z / d) s) ∧
    (∀ d ∈ N.divisors, Differentiable ℂ (rankinEpsteinIntegral f g d) ∧ ∀ s : ℂ,
      ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
        f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
          completedEpsteinZeta' ((N : ℂ) * z / d) s =
        rankinEpsteinIntegral f g d s - rankinPetersson f g / s - rankinPetersson f g / (1 - s)) ∧
    rankinPetersson f g = CuspForm.petersson g f ∧
    (f ≠ 0 → (rankinPetersson f f).im = 0 ∧ 0 < (rankinPetersson f f).re) := by
  have hN : 0 < N := Nat.pos_of_neZero N
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := RankinGamma1.rankin_convolution_continuation hk
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) f)
    (CuspForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g)
  simp only [CuspForm.coe_restrict] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6, rankinPetersson_eq f g, fun hf => ⟨(by
    rw [rankinPetersson_eq]; exact (CuspForm.petersson_self_pos hf).1),
    by rw [rankinPetersson_eq]; exact (CuspForm.petersson_self_pos hf).2⟩⟩

end MetaMathlibExt
