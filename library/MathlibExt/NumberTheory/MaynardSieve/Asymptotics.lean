/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
public import MathlibExt.NumberTheory.MaynardSieve.RiemannSums
import MathlibExt.NumberTheory.MaynardSieve.Discrepancy
import MathlibExt.NumberTheory.MaynardSieve.PrimeTranslates
import MathlibExt.NumberTheory.MaynardSieve.QuadraticForm
import MathlibExt.NumberTheory.MaynardSieve.TotientSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Maynard's sieve under a level of distribution

For Maynard's sieve weights with the modulus `W = ∏_{p ≤ D₀} p` and `R = N^e`, this module bounds
the sum of the weights over `[N, 2N)` from above and, under the Elliott–Halberstam estimate at a
level `θ > 2e`, the sum of the weights counted with the number of prime translates from below. The
two bounds give several primes among infinitely many translates of an admissible set.

## Main results

* `exists_eventually_sum_sieveWeight_le`: the upper bound.
* `exists_eventually_sum_primeShiftCount_mul_sieveWeight_ge`: the lower bound.
* `infinite_lt_primeShiftCount_of_isLipschitzProfile`: if `ρ I_k(F) < (θ/2) ∑_m J_k^{(m)}(F)` for a
  Lipschitz profile `F`, more than `ρ` of the numbers `n + h`, `h ∈ H`, are prime for infinitely
  many `n`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), no. 1, 383–413,
  Proposition 4.1 and Sections 5–6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology
open MathlibExt.NumberTheory.GPYMaynard WantedExt.NumberTheory.Polymath8b

/-- **Maynard's `J_k^{(m)}` is non-negative.** -/
private theorem maynardJ_nonneg {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) : 0 ≤ maynardJ k m F :=
  MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _

/-- **Primes dividing differences of the shifts.** If the shifts `hᵢ ≤ D₀` are distinct, every
prime dividing a difference `hᵢ - hⱼ` with `i ≠ j` divides `∏_{p ≤ D₀} p`. -/
private theorem dvd_primorial_of_dvd_sub {k : ℕ} {h : Fin k → ℕ} (hh : Function.Injective h)
    {D₀ : ℕ} (hD₀ : ∀ i, h i ≤ D₀) (i j : Fin k) (hij : i ≠ j) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Int.natAbs ((h i : ℤ) - h j)) : p ∣ primorial D₀ := by
  rw [hp.dvd_primorial_iff]
  have hne : Int.natAbs ((h i : ℤ) - h j) ≠ 0 := fun h0 => hij (hh (by omega))
  have hle : Int.natAbs ((h i : ℤ) - h j) ≤ D₀ := by
    have := hD₀ i
    have := hD₀ j
    omega
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans hle

/-- **The normalisation dominates `N / W`.** For `R = N^e` with `e > 0`, `N / W` is at most
`sieveNorm W k R N` for all large `N`. -/
private theorem eventually_div_le_sieveNorm {W : ℕ} (hW : 0 < W) (k : ℕ) {e : ℝ} (he0 : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) / W ≤ sieveNorm W k ((N : ℝ) ^ e) N := by
  have hc0 : 0 < (Nat.totient W : ℝ) / W :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  filter_upwards [((Real.tendsto_log_atTop.const_mul_atTop hc0).comp ((tendsto_rpow_atTop he0).comp
    tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop 1)] with N hN
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN)

/-- **Upper bound for the sum of Maynard's sieve weights.** Let `F` be a Lipschitz profile, let the
shifts `hᵢ` be distinct, let `R = N^e` with `0 < e < 1/2`, and let `η > 0`. If `D₀` is large enough
then, for `W = ∏_{p ≤ D₀} p`, every `v₀` and all large `N` (depending on `D₀` and `v₀`),
`∑_{N ≤ n < 2N} w_n ≤ (I_k(F) + η) (N / W) (φ(W)/W · log R)^k`, where
`w_n = sieveWeight W v₀ h F R n` and `I_k(F) = ∫_{[0,1]^k} F²`.

Source: introduced here, a one-sided form with a fixed modulus of the first asymptotic of [J.
Maynard, *Small gaps between primes* (arXiv version 3, Section 4, Proposition
4.1)][maynard2013small]. -/
theorem exists_eventually_sum_sieveWeight_le {k : ℕ} (h : Fin k → ℕ) (hh : Function.Injective h)
    (F : (Fin k → ℝ) → ℝ) (hF : IsLipschitzProfile k F) {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ D₀₀ : ℕ, ∀ D₀ ≥ D₀₀, ∀ v₀ : ℕ, ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Finset.Ico N (2 * N), sieveWeight (primorial D₀) v₀ h F ((N : ℝ) ^ e) n ≤
        (maynardI k F + η) * sieveNorm (primorial D₀) k ((N : ℝ) ^ e) N := by
  obtain ⟨B, -, hB⟩ := hF.exists_bound
  set err : ℕ → ℝ := fun D => B ^ 2 * 2 *
    ((1 + 4 / (D : ℝ)) ^ (k * k) - 1 + k * k * (4 / (D : ℝ))) with herr_def
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => (4 : ℝ) / D) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 4
    have h2 : Tendsto (fun D : ℕ => (1 + 4 / (D : ℝ)) ^ (k * k)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).pow (k * k)
    simpa [herr_def] using
      ((h2.sub_const 1).add (h1.const_mul ((k : ℝ) * k))).const_mul (B ^ 2 * 2)
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp
    (herr.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity)))
  refine ⟨max D₁ (max 2 (Finset.univ.sup h)), fun D₀ hD₀ v₀ => ?_⟩
  obtain ⟨hD₀1, hD₀'⟩ := max_le_iff.mp hD₀
  obtain ⟨hD₀2, hD₀h⟩ := max_le_iff.mp hD₀'
  have hdiff := dvd_primorial_of_dvd_sub hh fun i =>
    (Finset.le_sup (f := h) (Finset.mem_univ i)).trans hD₀h
  have hT := sqfreeTotientSqTail_primorial_le hD₀2
  set W := primorial D₀ with hW_def
  have hW : 0 < W := primorial_pos D₀
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  set c : ℝ := (Nat.totient W : ℝ) / W with hc
  have hc0 : 0 < c := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) hWpos
  obtain ⟨C, hC⟩ := exists_abs_sqfreeTotientSum_sub_le hW
  have hlog : ∀ᶠ R : ℝ in atTop, 0 < Real.log R :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have hR1 : ∀ᶠ R : ℝ in atTop, ∑ u ∈ tupleBox k ⌊R⌋₊,
      (∏ i, sqfreeWeight W (u i)) * F (fun i => Real.log (u i) / Real.log R) ^ 2 ≤
        (maynardI k F + η / 3) * (c * Real.log R) ^ k := by
    filter_upwards [(tendsto_sum_prod_mul_profile (sqfreeWeight W) (sqfreeWeight_nonneg W) hc0
      (fun M hM => hC M hM) _ hF.sq).eventually (gt_mem_nhds
        (show maynardI k F < maynardI k F + η / 3 by linarith)), hlog] with R hR hlogR
    rw [div_lt_iff₀ (by positivity)] at hR
    exact hR.le
  have hRN : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hRN.eventually (hR1.and ((eventually_sqfreeTotientSum_pow_le hW k).and hlog)),
    eventually_sum_abs_lamCoeff_sq_mul_log_pow_le W F hB (fun x hx => hF.sum_lt_one hx) he0 he1 0
      (show 0 < η / 3 / W by positivity), eventually_div_le_sieveNorm hW k he0]
    with N ⟨h1, h2, h3⟩ h4 h5
  set Rn : ℝ := (N : ℝ) ^ e with hRn
  have hS := (abs_le.mp (abs_sum_sieveWeight_sub_le h (v₀ := v₀) hW hdiff F Rn N)).2
  have hM := (abs_le.mp (abs_mainTermOne_sub_le W F hB Rn)).2
  replace hT := hT ⌊Rn⌋₊
  set T := sqfreeTotientSqTail W ⌊Rn⌋₊ with hT_def
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun s _ => sq_nonneg _
  set cl := (c * Real.log Rn) ^ k with hcl
  have hcl0 : 0 < cl := by positivity
  have hM1 : mainTermOne W F Rn ≤ (maynardI k F + 2 * η / 3) * cl := by
    have h6 : 0 ≤ (1 + T) ^ (k * k) - 1 + k * k * T := by
      have h7 : 1 ≤ (1 + T) ^ (k * k) := one_le_pow₀ (by linarith)
      have h8 : 0 ≤ (k : ℝ) * k * T := by positivity
      linarith
    have h9 : B ^ 2 * sqfreeTotientSum W ⌊Rn⌋₊ ^ k * ((1 + T) ^ (k * k) - 1 + k * k * T) ≤
        err D₀ * cl := by
      calc _ ≤ B ^ 2 * (2 * cl) *
            ((1 + 4 / (D₀ : ℝ)) ^ (k * k) - 1 + k * k * (4 / (D₀ : ℝ))) :=
            mul_le_mul (by gcongr) (by gcongr) h6 (by positivity)
        _ = err D₀ * cl := by simp only [herr_def]; ring
    have h10 := mul_le_mul_of_nonneg_right (hD₁ D₀ hD₀1).le hcl0.le
    linarith
  have h11 : (N : ℝ) / W * mainTermOne W F Rn ≤
      (maynardI k F + 2 * η / 3) * sieveNorm W k Rn N := by
    calc _ ≤ (N : ℝ) / W * ((maynardI k F + 2 * η / 3) * cl) := by gcongr
      _ = _ := by unfold sieveNorm; ring
  have h12 : η / 3 / W * N ≤ η / 3 * sieveNorm W k Rn N := by
    calc _ = η / 3 * ((N : ℝ) / W) := by ring
      _ ≤ _ := by gcongr
  rw [pow_zero, mul_one] at h4
  linarith

/-- **`e log N / log(2N + H₀) → e`.** -/
private theorem tendsto_mul_log_div_log (e : ℝ) (H₀ : ℕ) :
    Tendsto (fun N : ℕ => e * Real.log N / Real.log (2 * N + H₀)) atTop (𝓝 e) := by
  have hK : 0 < Real.log (2 + H₀) := Real.log_pos (by
    have : (0 : ℝ) ≤ H₀ := by positivity
    linarith)
  have h1 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => Real.log (2 + H₀) / (Real.log N + Real.log (2 + H₀)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (h1.atTop_add tendsto_const_nhds)
  have hlow : Tendsto (fun N : ℕ => Real.log N / (Real.log N + Real.log (2 + H₀)))
      atTop (𝓝 1) := by
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 ≤ Real.log N := Real.log_nonneg hN1
    field_simp
    ring
  have hsq : Tendsto (fun N : ℕ => Real.log N / Real.log (2 * N + H₀)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hH : (0 : ℝ) ≤ H₀ := by positivity
      have hl0 : 0 ≤ Real.log N := Real.log_nonneg hN1
      have hlpos : 0 < Real.log (2 * N + H₀) := Real.log_pos (by linarith)
      have hup : Real.log (2 * N + H₀) ≤ Real.log N + Real.log (2 + H₀) := by
        rw [← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact div_le_div_of_nonneg_left hl0 hlpos hup
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hH : (0 : ℝ) ≤ H₀ := by positivity
      have hlpos : 0 < Real.log (2 * N + H₀) := Real.log_pos (by linarith)
      rw [div_le_one hlpos]
      exact Real.log_le_log (by linarith) (by linarith)
  have := hsq.const_mul e
  rw [mul_one] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  simp only [mul_div_assoc]

/-- **The final numerical inequality of the lower bound.** -/
private theorem lower_bound_arith {e ε J κ ρ : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hJ0 : 0 ≤ J) (hκ : 0 ≤ κ) (hρ : e - ε ≤ ρ) (hρ' : ρ ≤ e) :
    e * J - ε * (3 * κ + 3 * J) ≤ ρ * (J - κ * ε - ε * (J + κ * ε)) := by
  have hκε : κ * ε ≤ κ := by nlinarith
  have hκε0 : 0 ≤ κ * ε := by positivity
  have hεJ : ε * (J + κ * ε) ≤ J + κ := by nlinarith
  have hεJ0 : 0 ≤ ε * (J + κ * ε) := by positivity
  have hεκ : 0 ≤ ε * κ := by positivity
  have hεJ' : 0 ≤ ε * J := by positivity
  set S := J - κ * ε - ε * (J + κ * ε) with hS
  have hS1 : S ≤ J := by linarith
  have hS2 : -(J + 2 * κ) ≤ S := by linarith
  have heS : e * J - ε * (κ + J) ≤ e * S := by
    have h1 : κ * ε + ε * (J + κ * ε) ≤ 2 * (ε * (κ + J)) := by nlinarith
    have h2 : e * (κ * ε + ε * (J + κ * ε)) ≤ (1 / 2) * (2 * (ε * (κ + J))) :=
      mul_le_mul he1.le h1 (by positivity) (by norm_num)
    have h3 : e * S = e * J - e * (κ * ε + ε * (J + κ * ε)) := by rw [hS]; ring
    linarith
  rcases le_or_gt 0 S with h0 | h0
  · have h1 : (e - ε) * S ≤ ρ * S := mul_le_mul_of_nonneg_right hρ h0
    have h2 : ε * S ≤ ε * J := mul_le_mul_of_nonneg_left hS1 hε0.le
    nlinarith
  · have h1 : e * S ≤ ρ * S := mul_le_mul_of_nonpos_right hρ' h0.le
    nlinarith

/-- **Lower bound for Maynard's sieve weights counted with prime translates.** Let `F` be a
Lipschitz profile, let the shifts `hᵢ` be distinct, assume the Elliott–Halberstam estimate at a
level `θ ≤ 1`, let `R = N^e` with `0 < e < θ/2`, and let `η > 0`. If `D₀` is large enough then, for
`W = ∏_{p ≤ D₀} p`, every `v₀` with all `v₀ + hᵢ` coprime to `W` and all large `N` (depending on
`D₀` and `v₀`), `(e ∑_m J_k^{(m)}(F) - η) (N / W) (φ(W)/W · log R)^k ≤ ∑_{N ≤ n < 2N} P(n) w_n`,
where `w_n = sieveWeight W v₀ h F R n`, `P(n)` is the number of `m` with `n + h_m` prime, and
`J_k^{(m)}(F)` is Maynard's functional `maynardJ k m F`.

Source: introduced here, a one-sided form with a fixed modulus of the second asymptotic of [J.
Maynard, *Small gaps between primes* (arXiv version 3, Section 4, Proposition
4.1)][maynard2013small]. -/
theorem exists_eventually_sum_primeShiftCount_mul_sieveWeight_ge {k : ℕ} (h : Fin k → ℕ)
    (hh : Function.Injective h) (F : (Fin k → ℝ) → ℝ) (hF : IsLipschitzProfile k F) {θ e : ℝ}
    (hθ1 : θ ≤ 1) (hEH : ElliottHalberstamAt θ) (he0 : 0 < e) (heθ : e < θ / 2) {η : ℝ}
    (hη : 0 < η) :
    ∃ D₀₀ : ℕ, ∀ D₀ ≥ D₀₀, ∀ v₀ : ℕ, (∀ i, Nat.Coprime (v₀ + h i) (primorial D₀)) →
      ∀ᶠ N : ℕ in atTop,
        (e * ∑ m, maynardJ k m F - η) * sieveNorm (primorial D₀) k ((N : ℝ) ^ e) N ≤
          ∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount (Finset.univ.image h) n : ℝ) *
            sieveWeight (primorial D₀) v₀ h F ((N : ℝ) ^ e) n := by
  have he1 : e < 1 / 2 := by linarith
  set Jt := ∑ m, maynardJ k m F with hJt
  have hJt0 : 0 ≤ Jt := Finset.sum_nonneg fun m _ => maynardJ_nonneg m F
  have hden : (0 : ℝ) < 4 * k + 3 * Jt + 1 := by positivity
  set ε : ℝ := min 1 (η / (4 * k + 3 * Jt + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : ε * (4 * k + 3 * Jt + 1) ≤ η := (le_div_iff₀ hden).mp (min_le_right _ _)
  clear_value ε Jt
  choose D₁ hD₁ using fun m : Fin k => exists_mainTermTwo_ge F hF m hε0
  refine ⟨max (Finset.univ.sup D₁) (Finset.univ.sup h), fun D₀ hD₀ v₀ hv₀ => ?_⟩
  obtain ⟨hD₀1, hD₀h⟩ := max_le_iff.mp hD₀
  have hdiff := dvd_primorial_of_dvd_sub hh fun i =>
    (Finset.le_sup (f := h) (Finset.mem_univ i)).trans hD₀h
  have hD₁' : ∀ m, D₁ m ≤ D₀ := fun m => (Finset.le_sup (Finset.mem_univ m)).trans hD₀1
  set W := primorial D₀ with hW_def
  have hW : 0 < W := primorial_pos D₀
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  set c : ℝ := (Nat.totient W : ℝ) / W with hc
  have hφ : (0 : ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.mpr hW
  have hc0 : 0 < c := by positivity
  set H₀ := Finset.univ.sup h with hH₀
  have hRN : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he0).comp tendsto_natCast_atTop_atTop
  filter_upwards [
    eventually_all.2 fun m : Fin k => eventually_abs_sum_vonMangoldt_mul_sieveWeight_sub_le h hW
      hv₀ hdiff F hF hθ1 hEH he0 heθ m (show 0 < ε / W by positivity),
    eventually_sum_vonMangoldt_mul_sieveWeight_le h hh (H₀ := H₀)
      (fun i => Finset.le_sup (Finset.mem_univ i)) (W := W) (v₀ := v₀) (e := e) F hF (by linarith)
      (show 0 < ε / W by positivity),
    eventually_all.2 fun m : Fin k => eventually_abs_sum_vonMangoldt_Ico_sub_le (h m) hε0,
    eventually_all.2 fun m : Fin k => hRN.eventually (hD₁ m D₀ (hD₁' m)),
    eventually_div_le_sieveNorm hW k he0,
    hRN.eventually (Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)),
    (tendsto_mul_log_div_log e H₀).eventually (eventually_ge_nhds (show e - ε < e by linarith)),
    eventually_ge_atTop 3] with N h1 h2 h3 h4 h5 h6 h7 hN3
  set Rn : ℝ := (N : ℝ) ^ e with hRn
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hH₀0 : (0 : ℝ) ≤ H₀ := Nat.cast_nonneg _
  have hlogR : Real.log Rn = e * Real.log N := Real.log_rpow hNpos e
  set ℓ := Real.log (2 * N + H₀) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  have hℓ0 : 0 < ℓ := by linarith
  set cl := c * Real.log Rn with hcl
  have hcl0 : 0 < cl := by positivity
  set S := sieveNorm W k Rn N with hS
  have hSdef : S = (N : ℝ) / W * cl ^ k := rfl
  have hS0 : 0 < S := by rw [hSdef]; positivity
  have hεS : ε / W * N ≤ ε * S := by
    calc ε / W * N = ε * ((N : ℝ) / W) := by ring
      _ ≤ ε * S := by gcongr
  have hid : (N : ℝ) * cl ^ (k + 1) / (Nat.totient W) = S * Real.log Rn := by
    have hφc : (Nat.totient W : ℝ) = c * W := by rw [hc]; field_simp
    rw [hSdef, pow_succ, hφc, show cl = c * Real.log Rn from hcl]
    field_simp
  set κ : Fin k → ℝ := fun m => maynardJ k m F - ε - ε * (maynardJ k m F + ε) with hκ
  set T : Fin k → ℝ := fun m => ∑ n ∈ Finset.Ico N (2 * N),
    (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) * sieveWeight W v₀ h F Rn n with hT
  have hm : ∀ m : Fin k, S * Real.log Rn * κ m - ε * S ≤ T m := by
    intro m
    have hV := (abs_le.mp (h1 m)).1
    set X := ∑ n ∈ Finset.Ico N (2 * N), (ArithmeticFunction.vonMangoldt (n + h m) : ℝ) with hX
    set M := mainTermTwo W F Rn m with hM
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    have hXN := h3 m
    have hMb := h4 m
    set J := maynardJ k m F with hJ
    have hJ0 : 0 ≤ J := maynardJ_nonneg m F
    have hpow : 0 < cl ^ (k + 1) := pow_pos hcl0 _
    have hXM : (N : ℝ) * cl ^ (k + 1) * κ m ≤ X * M := by
      have e1 : X * ((J - ε) * cl ^ (k + 1)) ≤ X * M := mul_le_mul_of_nonneg_left hMb hX0
      have e2 : |(J - ε) * cl ^ (k + 1)| ≤ (J + ε) * cl ^ (k + 1) := by
        rw [abs_mul, abs_of_pos hpow]
        refine mul_le_mul_of_nonneg_right ?_ hpow.le
        rw [abs_le]
        constructor <;> linarith
      have e3 : |(X - N) * ((J - ε) * cl ^ (k + 1))| ≤ ε * N * ((J + ε) * cl ^ (k + 1)) := by
        rw [abs_mul]
        exact mul_le_mul hXN e2 (abs_nonneg _) (by positivity)
      have e4 := (abs_le.mp e3).1
      have e5 : (N : ℝ) * cl ^ (k + 1) * κ m =
          N * ((J - ε) * cl ^ (k + 1)) - ε * N * ((J + ε) * cl ^ (k + 1)) := by
        simp only [hκ]
        ring
      have e6 : (X - N) * ((J - ε) * cl ^ (k + 1)) =
          X * ((J - ε) * cl ^ (k + 1)) - N * ((J - ε) * cl ^ (k + 1)) := by ring
      rw [e5]
      linarith
    have hXMφ : S * Real.log Rn * κ m ≤ X / (Nat.totient W) * M := by
      rw [← hid]
      calc (N : ℝ) * cl ^ (k + 1) / (Nat.totient W) * κ m
          = (N : ℝ) * cl ^ (k + 1) * κ m / (Nat.totient W) := by ring
        _ ≤ X * M / (Nat.totient W) := by gcongr
        _ = X / (Nat.totient W) * M := by ring
    simp only [hT]
    linarith
  set S₂ := ∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount (Finset.univ.image h) n : ℝ) *
    sieveWeight W v₀ h F Rn n with hS₂
  set Sk := Jt - k * ε - ε * (Jt + k * ε) with hSk
  have hsum : S * Real.log Rn * Sk - k * (ε * S) ≤ ℓ * S₂ + ε * S := by
    have hsumκ : ∑ m, κ m = Sk := by
      simp only [hκ, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hJt, hSk]
    calc _ = ∑ m, (S * Real.log Rn * κ m - ε * S) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumκ, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ m, T m := Finset.sum_le_sum fun m _ => hm m
      _ ≤ _ := h2.trans (by linarith)
  have hρ' : Real.log Rn / ℓ ≤ e := by
    rw [hlogR, div_le_iff₀ hℓ0]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hNpos (by linarith)) he0.le
  have hmain : S * (Real.log Rn / ℓ * Sk) - (k + 1) * (ε * S) ≤ S₂ := by
    have e1 : (S * Real.log Rn * Sk - (k + 1) * (ε * S)) / ℓ ≤ S₂ := by
      rw [div_le_iff₀ hℓ0]
      linarith
    have e2 : (k + 1) * (ε * S) / ℓ ≤ (k + 1) * (ε * S) :=
      div_le_self (by positivity) hℓ1
    calc _ ≤ S * (Real.log Rn / ℓ * Sk) - (k + 1) * (ε * S) / ℓ := by linarith
      _ = (S * Real.log Rn * Sk - (k + 1) * (ε * S)) / ℓ := by ring
      _ ≤ S₂ := e1
  have hfin : e * Jt - η ≤ Real.log Rn / ℓ * Sk - (k + 1) * ε := by
    have h8 := lower_bound_arith he0 he1 hε0 hε1 hJt0 (Nat.cast_nonneg k)
      (show e - ε ≤ Real.log Rn / ℓ by rw [hlogR]; exact h7) hρ'
    rw [hSk]
    linarith
  calc (e * Jt - η) * S ≤ (Real.log Rn / ℓ * Sk - (k + 1) * ε) * S :=
        mul_le_mul_of_nonneg_right hfin hS0.le
    _ = S * (Real.log Rn / ℓ * Sk) - (k + 1) * (ε * S) := by ring
    _ ≤ S₂ := hmain

/-- **A residue avoiding every shift.** If the shifts `hᵢ` form an admissible set, that is, for
every prime `p` some residue class modulo `p` contains none of them, then for every `D₀` some
natural number `v₀` has every `v₀ + hᵢ` coprime to `∏_{p ≤ D₀} p`. -/
private theorem exists_coprime_shift {k : ℕ} (h : Fin k → ℕ)
    (hadm : MetaMathlibExt.IsAdmissibleFinset (Finset.univ.image fun i => (h i : ℤ))) (D₀ : ℕ) :
    ∃ v₀ : ℕ, ∀ i, Nat.Coprime (v₀ + h i) (primorial D₀) := by
  classical
  have hr : ∀ p : ℕ, ∃ r : ZMod p, p.Prime → ∀ i, ((h i : ℕ) : ZMod p) ≠ r := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨r, hr⟩ := hadm p hp
      exact ⟨r, fun _ i => by
        have := hr (h i : ℤ) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        simpa using this⟩
    · exact ⟨0, fun h' => absurd h' hp⟩
  choose r hr using hr
  obtain ⟨v₀, hv₀⟩ := Nat.chineseRemainderOfFinset (fun p => (-(r p)).val) id
    ((Finset.range (D₀ + 1)).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).2).mpr hpq)
  refine ⟨v₀, fun i => ?_⟩
  unfold primorial
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpp := (Finset.mem_filter.mp hp).2
  have := Fact.mk hpp
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hdvd => ?_)
  have h0 : ((v₀ + h i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hv : (v₀ : ZMod p) = -(r p) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hv₀ p hp)
    simpa using this
  push_cast at h0
  rw [hv] at h0
  exact hr p hpp i (by linear_combination h0)

/-- **Prime-rich translates from a Lipschitz profile.** Let `H` be an admissible set of `k` natural
numbers, assume the Elliott–Halberstam estimate at a level `θ ≤ 1`, and let `F` be a Lipschitz
profile on `ℝ^k`. If `ρ I_k(F) < (θ/2) ∑_m J_k^{(m)}(F)` for a real number `ρ`, then for infinitely
many natural numbers `n` more than `ρ` of the numbers `n + h`, `h ∈ H`, are prime. Here `I_k` and
`J_k^{(m)}` are Maynard's functionals `maynardI` and `maynardJ`.

Source: introduced here, the form for one Lipschitz profile of [J. Maynard, *Small gaps between
primes* (arXiv version 3, Section 4, Propositions 4.1 and 4.2)][maynard2013small]. -/
theorem infinite_lt_primeShiftCount_of_isLipschitzProfile {H : Finset ℕ} {k : ℕ} (hk : H.card = k)
    (hH : MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)))
    {F : (Fin k → ℝ) → ℝ} (hF : IsLipschitzProfile k F) {θ ρ : ℝ} (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt θ) (hlt : ρ * maynardI k F < θ / 2 * ∑ m, maynardJ k m F) :
    {n : ℕ | ρ < primeShiftCount H n}.Infinite := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · rw [Set.eq_univ_of_forall (s := {n : ℕ | ρ < primeShiftCount H n}) fun n =>
      hρ.trans_le (Nat.cast_nonneg _)]
    exact Set.infinite_univ
  obtain ⟨h, hinj, himage⟩ : ∃ h : Fin k → ℕ, Function.Injective h ∧ Finset.univ.image h = H :=
    ⟨H.orderEmbOfFin hk, (H.orderEmbOfFin hk).injective, H.image_orderEmbOfFin_univ hk⟩
  have hadm : MetaMathlibExt.IsAdmissibleFinset (Finset.univ.image fun i => (h i : ℤ)) := by
    rw [← himage, Finset.image_image] at hH
    exact hH
  set I := maynardI k F with hI
  set J := ∑ m, maynardJ k m F with hJ
  have hI0 : 0 ≤ I := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hJ0 : 0 < J := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun m _ => maynardJ_nonneg m F) fun h0 => ?_
    rw [← h0, mul_zero] at hlt
    exact absurd hlt (not_lt.mpr (mul_nonneg hρ hI0))
  obtain ⟨e, he, heθ⟩ := exists_between ((div_lt_iff₀ hJ0).mpr hlt)
  have he0 : 0 < e := (div_nonneg (mul_nonneg hρ hI0) hJ0.le).trans_lt he
  have hgap : 0 < e * J - ρ * I := sub_pos.mpr ((div_lt_iff₀ hJ0).mp he)
  set η := (e * J - ρ * I) / (2 * (1 + ρ)) with hη_def
  have hη : 0 < η := by positivity
  have hη' : η * (1 + ρ) < e * J - ρ * I := by
    have h1 : η * (1 + ρ) = (e * J - ρ * I) / 2 := by rw [hη_def]; field_simp
    linarith
  obtain ⟨D₁, hD₁⟩ := exists_eventually_sum_sieveWeight_le h hinj F hF he0 (by linarith) hη
  obtain ⟨D₂, hD₂⟩ := exists_eventually_sum_primeShiftCount_mul_sieveWeight_ge h hinj F hF hθ1
    hEH he0 heθ hη
  obtain ⟨v₀, hv₀⟩ := exists_coprime_shift h hadm (max D₁ D₂)
  rw [← himage]
  refine infinite_lt_primeShiftCount_of_eventually_sum_pos _
    (fun N n => sieveWeight (primorial (max D₁ D₂)) v₀ h F ((N : ℝ) ^ e) n)
    (fun N n => sieveWeight_nonneg _ _ _ _ _ _) ρ ?_
  have hW : 0 < primorial (max D₁ D₂) := primorial_pos _
  filter_upwards [hD₁ _ (le_max_left _ _) v₀, hD₂ _ (le_max_right _ _) v₀ hv₀,
    eventually_div_le_sieveNorm hW k he0, eventually_ge_atTop 1] with N h1 h2 h3 hN
  have hS : 0 < sieveNorm (primorial (max D₁ D₂)) k ((N : ℝ) ^ e) N :=
    (div_pos (by exact_mod_cast hN) (by exact_mod_cast hW)).trans_le h3
  set S := sieveNorm (primorial (max D₁ D₂)) k ((N : ℝ) ^ e) N with hS_def
  have hsplit : ∑ n ∈ Finset.Ico N (2 * N),
      ((primeShiftCount (Finset.univ.image h) n : ℝ) - ρ) *
        sieveWeight (primorial (max D₁ D₂)) v₀ h F ((N : ℝ) ^ e) n =
      ∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount (Finset.univ.image h) n : ℝ) *
        sieveWeight (primorial (max D₁ D₂)) v₀ h F ((N : ℝ) ^ e) n -
      ρ * ∑ n ∈ Finset.Ico N (2 * N),
        sieveWeight (primorial (max D₁ D₂)) v₀ h F ((N : ℝ) ^ e) n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have h4 := mul_le_mul_of_nonneg_left h1 hρ
  have h5 : 0 < (e * J - η - ρ * (I + η)) * S := mul_pos (by linarith) hS
  linarith

end MathlibExt.NumberTheory.MaynardSieve
