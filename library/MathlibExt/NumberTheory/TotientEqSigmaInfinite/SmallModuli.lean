/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ResidueClassCharacterSums
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LSeries.ZeroCounts
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ZeroFreeRegion
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ZeroDensity
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PsiCharMean
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ExplicitFormula
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros

/-!
# Primes in a residue class to a small prime modulus

The bounds for character sums over primes are the case of prime moduli of the prime number theorem
of Gallagher. The bounds allow at most one exceptional prime modulus (Landau–Page).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Filter

section ZeroSums

open ComplexZeroCounts

open Finset Real

-- Interpolate the bounds with factors 1 / ‖z‖ and log x using weights re z and 1 - re z.
-- This leaves no logarithmic loss when re z is close to 1 and remains uniform near 0.
private theorem kernel_le {x : ℝ} (hx : 1 ≤ x) {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) :
    ‖((x : ℂ) ^ z - 1) / z‖ ≤ 4 * x * exp (-(log x * (1 - z.re) / 2)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  have hn := hz.trans_le (Complex.re_le_norm z)
  let L := log x
  let E := exp (L * z.re)
  let F := ‖((x : ℂ) ^ z - 1) / z‖
  have hp : ‖(x : ℂ) ^ z‖ = E := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'), ← Complex.ofReal_log hx0.le,
      Complex.norm_exp, Complex.re_ofReal_mul]
  have hE : 1 ≤ E := Real.one_le_exp (by unfold L; positivity)
  have hF : F * ‖z‖ = ‖(x : ℂ) ^ z - 1‖ := by
    unfold F
    rw [norm_div, div_mul_cancel₀ _ hn.ne']
  have h1 : F * ‖z‖ ≤ 2 * E := by
    rw [hF]
    refine (norm_sub_le ..).trans ?_
    rw [hp, norm_one]; linarith
  have h2 : F ≤ 2 * E * L := by
    rcases le_total 1 (L * ‖z‖) with h|h
    · apply le_of_mul_le_mul_right _ hn
      rw [mul_assoc]
      exact h1.trans (le_mul_of_one_le_right (by linarith) h)
    · apply le_of_mul_le_mul_right _ hn
      rw [hF, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'), ← Complex.ofReal_log hx0.le]
      have he : ‖(log x : ℂ) * z‖ = L * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
      refine (Complex.norm_exp_sub_one_le (he.trans_le h)).trans ?_
      rw [he, mul_assoc (2 * E)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by unfold L; positivity)
  have h3 : F * z.re ≤ 2 * E :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (by unfold F; positivity)).trans h1
  let d := L * (1 - z.re) / 2
  have hd : 1 + L * (1 - z.re) ≤ 2 * exp d := by
    unfold d; linarith [Real.add_one_le_exp (L * (1 - z.re) / 2)]
  calc
    F ≤ 2 * E * (1 + L * (1 - z.re)) := by
      linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hz'.le)]
    _ ≤ 2 * E * (2 * exp d) := mul_le_mul_of_nonneg_left hd (by linarith)
    _ = 4 * x * exp (-d) := by
      have hh : E * exp d = x * exp (-d) := by
        unfold E d L
        rw [← exp_add, show log x * z.re + log x * (1 - z.re) / 2 =
          log x + -(log x * (1 - z.re) / 2) by ring, exp_add, exp_log hx0]
      linarith

-- For n ≤ (1 - re z) log U < n + 1 the kernel is at most zeroWeight n. Counting all
-- zeros with re z ≥ zeroLevel n instead only enlarges the bound. The density estimate costs
-- exp (D (n + 1)), leaving a summable exp (-n) after multiplication by this weight.
private noncomputable def zeroWeight (x A c D : ℝ) (n : ℕ) : ℝ :=
  4 * x * exp (-(c * A)) * exp (-((D + 1) * n))

private noncomputable def zeroLevel (U : ℝ) (n : ℕ) : ℝ := 1 - (n + 1) / log U

private theorem zeroSum_le {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1)
    {x A c D U : ℝ} (hx : 1 ≤ x) (hA : 0 < A) (hD : 0 < D) (hU : 2 ≤ U)
    (hlog : 2 * (A + D + 1) * log U ≤ log x)
    (hzf : ∀ z : ℂ, |z.im| ≤ U → 1 - c / log U ≤ z.re → χ.LFunction z ≠ 0) :
    ‖zeroSum χ x U‖ ≤ ∑ n ∈ range (⌊log U⌋₊ + 1), zeroWeight x A c D n *
      (countWithMultiplicity χ.LFunction (lZeros χ (zeroLevel U n) U) : ℝ) := by
  let S := (lZeros_finite hχ 0 U).toFinset
  let m (z : ℂ) := ((analyticOrderAt χ.LFunction z).toNat : ℝ)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < log U := Real.log_pos (by linarith)
  have hw (n : ℕ) : 0 ≤ zeroWeight x A c D n := by unfold zeroWeight; positivity
  have hset : {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ U ∧ χ.LFunction s = 0} = lZeros χ 0 U := by
    ext s
    simp only [lZeros, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.le, h⟩, fun h => h.2⟩
  rw [zeroSum, hset, finsum_mem_eq_finite_toFinset_sum _ (lZeros_finite hχ 0 U)]
  calc
    _ ≤ ∑ z ∈ S, ∑ n ∈ range (⌊log U⌋₊ + 1),
        if zeroLevel U n ≤ z.re then zeroWeight x A c D n * m z else 0 := by
      apply norm_sum_le_of_le
      intro z hz
      obtain ⟨-, hp, hlt, hi, he⟩ := (lZeros_finite hχ 0 U).mem_toFinset.mp hz
      let u := (1 - z.re) * log U
      let j := ⌊u⌋₊
      have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hlt.le) hL.le
      have hju : (j : ℝ) ≤ u := Nat.floor_le hu
      have hj : j ∈ range (⌊log U⌋₊ + 1) := mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (by unfold u; nlinarith)))
      have hzc : c ≤ u := by
        rw [← div_le_iff₀ hL]
        have hh := lt_of_not_ge (fun h => hzf z hi h he)
        linarith
      have hlevel : zeroLevel U j ≤ z.re := by
        have h := Nat.lt_floor_add_one u
        unfold zeroLevel
        rw [sub_le_comm, le_div_iff₀ hL]
        exact h.le
      refine le_trans ?_ (single_le_sum (fun n _ => ?_) hj)
      · rw [ite_eq_left hlevel, norm_mul, Complex.norm_natCast, mul_comm _ (m z)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (kernel_le hx hp hlt).trans ?_
        rw [zeroWeight, mul_assoc (4 * x), ← exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have ht := mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hlt.le)
        have ha := mul_le_mul_of_nonneg_left hzc hA.le
        have hb := mul_le_mul_of_nonneg_left hju (show 0 ≤ D + 1 by positivity)
        unfold u at ha hb
        linarith
      · split <;> [exact mul_nonneg (hw _) (by unfold m; positivity); exact le_rfl]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      have hs : S.filter (fun z => zeroLevel U n ≤ z.re) =
          (lZeros_finite hχ (zeroLevel U n) U).toFinset := by
        ext z
        simp only [S, mem_filter, Set.Finite.mem_toFinset, lZeros, Set.mem_ofPred_eq]
        grind
      rw [← sum_filter, hs, ← mul_sum, countWithMultiplicity,
        finsum_mem_eq_finite_toFinset_sum _ (lZeros_finite hχ (zeroLevel U n) U), Nat.cast_sum]

open scoped Classical in
private theorem sumZeros_le {r : ℕ} [NeZero r] {x A c D U : ℝ} (hx : 1 ≤ x)
    (hA : 0 < A) (hD : 0 < D) (hU : 2 ≤ U) (hlog : 2 * (A + D + 1) * log U ≤ log x)
    (hzf : ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ z : ℂ, |z.im| ≤ U →
      1 - c / log U ≤ z.re → χ.LFunction z ≠ 0)
    (hdens : ∀ σ, (zeroCount r σ U : ℝ) ≤ D * U ^ (D * (1 - σ))) :
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ r), ‖zeroSum χ x U‖ ≤
      8 * exp (-(c * A)) * D * exp D * x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < log U := log_pos (by linarith)
  let W := zeroWeight x A c D
  let I := range (⌊log U⌋₊ + 1)
  let H := 4 * x * exp (-(c * A)) * D * exp D
  have hH : 0 ≤ H := by unfold H; positivity
  calc
    _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ r), ∑ n ∈ I, W n *
        (countWithMultiplicity χ.LFunction (lZeros χ (zeroLevel U n) U) : ℝ) := by
      apply sum_le_sum
      intro χ hχ
      exact zeroSum_le (mem_erase.mp hχ).1 hx hA hD hU hlog (hzf χ (mem_erase.mp hχ).1)
    _ = ∑ n ∈ I, W n * (zeroCount r (zeroLevel U n) U : ℝ) := by
      rw [sum_comm]
      simp only [zeroCount, dite_eq_right (NeZero.ne r), Nat.cast_sum, mul_sum]
    _ ≤ ∑ n ∈ I, H * (1 / 2 : ℝ) ^ n := by
      apply sum_le_sum
      intro n _
      have he : U ^ (D * (1 - zeroLevel U n)) = exp (D * (n + 1)) := by
        rw [Real.rpow_def_of_pos (by linarith), zeroLevel, sub_sub_cancel]
        congr 1
        field_simp
      refine (mul_le_mul_of_nonneg_left (hdens _) (by unfold W zeroWeight; positivity)).trans ?_
      rw [he]
      calc
        _ = H * exp (-1) ^ n := by
          have heq : exp (-((D + 1) * n)) * exp (D * (n + 1)) = exp D * exp (-1) ^ n := by
            rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; ring
          unfold W zeroWeight H
          linear_combination 4 * x * exp (-(c * A)) * D * heq
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hH
          apply pow_le_pow_left₀ (exp_pos _).le _ n
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
    _ ≤ H * 2 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hH
    _ = _ := by unfold H; ring

open scoped Classical in
private theorem theta_formula_error {r : ℕ} [NeZero r] {x : ℕ} {C U : ℝ}
    (hr : r.Prime) (hrx : (r : ℝ) ≤ x) (hC : 0 < C) (hU : 2 ≤ U)
    (hUx : U ≤ √(x : ℝ))
    (he : ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
      ‖∑ n ∈ range (x + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n +
        zeroSum χ x U‖ ≤ C * (x / U) * log (r * (x : ℝ)) ^ 2) :
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ r),
        ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, χ p * log p‖ ≤
      r * ((2 + 4 * C) * (x / U) * log x ^ 2) +
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ r), ‖zeroSum χ x U‖ := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hx0 := hr0.trans_le hrx
  have hU0 : 0 < U := by linarith
  have hs : √(x : ℝ) ≤ (x : ℝ) / U := by
    rw [le_div_iff₀ hU0]
    exact (mul_le_mul_of_nonneg_left hUx (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
  have hl : log (r * (x : ℝ)) ^ 2 ≤ (2 * log x) ^ 2 := by
    rw [log_mul hr0.ne' hx0.ne']
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.log_le_log hr0 hrx]) _
  let E := (2 + 4 * C) * (x / U) * log x ^ 2
  have hE : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ r), (E + ‖zeroSum χ x U‖) := by
      apply sum_le_sum
      intro χ hχ
      let P := ∑ n ∈ range (x + 1), χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      have he' : ‖P + zeroSum χ x U‖ ≤ C * (x / U) * log (r * (x : ℝ)) ^ 2 := by
        simpa only [P, mul_comm (χ _)] using he χ (mem_erase.mp hχ).1
      have hP := (norm_sub_norm_le P (-zeroSum χ x U))
      rw [norm_neg, sub_neg_eq_add] at hP
      have ht := (norm_sub_norm_le _ P).trans (thetaChar_sub_psiChar χ x)
      have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ C * (x / U) by positivity)
      have hg := mul_le_mul_of_nonneg_right hs (sq_nonneg (log x))
      unfold E
      linarith only [ht, hP, he', hh, hg]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ hE
      apply Nat.cast_le.mpr
      apply card_erase_le.trans
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le r

private theorem log_error_small {ε C : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ T : ℝ in atTop, (2 + 4 * C) * (K * log T) ^ 2 / T ≤ ε / 2 := by
  have ht := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
  have h : Tendsto (fun T : ℝ => log T ^ 2 / T) atTop (nhds 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using ht
  have hc := h.const_mul ((2 + 4 * C) * K ^ 2)
  rw [mul_zero] at hc
  filter_upwards [hc.eventually_le_const (half_pos hε)] with T hT
  convert hT using 1
  ring

open scoped Classical in
/-- **Log-weighted character sums over primes for prime moduli, with at most one exceptional
modulus.** For every `ε > 0` there is `B ≥ 1` such that for every real `K` and every large enough
real `T` there is a natural number `r₁` with this property: for every prime `r ≤ T` other than
`r₁` and every natural number `x` with `T ^ B ≤ x ≤ T ^ K`, the sum over the nontrivial Dirichlet
characters `χ` modulo `r` of `‖∑_{p ≤ x, p prime} χ(p) log p‖` is at most `ε x`. -/
private theorem char_theta_sum_small (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℝ, ∀ᶠ T : ℝ in atTop, ∃ r₁ : ℕ, ∀ r : ℕ, r.Prime → (r : ℝ) ≤ T →
      r ≠ r₁ → ∀ x : ℕ, T ^ B ≤ (x : ℝ) → (x : ℝ) ≤ T ^ K →
        ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
          ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, χ p * Real.log p‖ ≤ ε * x := by
  obtain ⟨C, hC, he⟩ := explicitFormula_bound
  obtain ⟨c, hc, hz⟩ := zeroFreeRegionPrime
  obtain ⟨D, hD, hd⟩ := logFreeZeroDensityPrime
  have ht : Tendsto (fun A : ℝ => exp (-(c * A))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have ht' := ((ht.const_mul 8).mul_const D).mul_const (exp D)
  simp only [mul_zero, zero_mul] at ht'
  obtain ⟨A, hA, hsmall⟩ := ((eventually_gt_atTop 0).and
    (ht'.eventually_le_const (half_pos hε))).exists
  let B := 4 * (A + D + 1)
  have hB : 4 ≤ B := by unfold B; linarith
  refine ⟨B, by linarith, fun K => ?_⟩
  -- Truncate at T², not T: summing the explicit formula errors costs up to T characters.
  have ht2 : Tendsto (fun T : ℝ => T ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (2 : ℝ), ht2.eventually hz,
    log_error_small (C := C) hε K] with T hT hzf herror
  obtain ⟨r₁, hr₁⟩ := hzf
  refine ⟨r₁, ?_⟩
  intro r hr hrT hne x hx hxK
  let : NeZero r := ⟨hr.ne_zero⟩
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT2 : T ≤ T ^ 2 := le_self_pow₀ hT1 (by decide)
  have hU := hT.trans hT2
  have hU1 : 1 ≤ T ^ 2 := hT1.trans hT2
  have hsq : (T ^ 2) ^ 2 ≤ (x : ℝ) := by
    have h4 := (Real.rpow_le_rpow_of_exponent_le hT1 hB).trans hx
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
    rw [← pow_mul]
    exact h4
  have hUx := (le_self_pow₀ hU1 (by decide : (2 : ℕ) ≠ 0)).trans hsq
  have hx1 := hU1.trans hUx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 2 * (A + D + 1) * log (T ^ 2) ≤ log x := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hT0 B) hx
    rw [Real.log_rpow hT0] at h
    rw [Real.log_pow]
    unfold B at h
    push_cast
    linarith
  have hK : log x ≤ K * log T := by
    have hh := Real.log_le_log hx0 hxK
    rwa [Real.log_rpow hT0] at hh
  have hrU := hrT.trans hT2
  have hdens (σ : ℝ) : (zeroCount r σ (T ^ 2) : ℝ) ≤ D * (T ^ 2) ^ (D * (1 - σ)) := by
    refine le_trans ?_ (hd _ hU σ)
    apply Nat.cast_le.mpr
    have hm : r ∈ (range (⌊T ^ 2⌋₊ + 1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hrU)), hr⟩
    exact single_le_sum (f := fun p => zeroCount p σ (T ^ 2)) (fun _ _ => Nat.zero_le _) hm
  have hsum := sumZeros_le hx1 hA hD hU hlog (hr₁ r hr hrU hne) hdens
  have hmain := theta_formula_error hr (hrU.trans hUx) hC hU
    ((Real.le_sqrt (sq_nonneg T) hx0.le).mpr hsq) (by
      intro χ hχ
      simpa only [Nat.floor_natCast] using he r hr χ hχ x (T ^ 2) hU hUx)
  have herr : (r : ℝ) * ((2 + 4 * C) * (x / T ^ 2) * log x ^ 2) ≤ ε / 2 * x := by
    calc
      _ ≤ T * ((2 + 4 * C) * (x / T ^ 2) * (K * log T) ^ 2) := by
        apply mul_le_mul hrT _ (by positivity) hT0.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg x) hK 2)
          (by positivity)
      _ = ((2 + 4 * C) * (K * log T) ^ 2 / T) * x := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right herror hx0.le
  refine hmain.trans ?_
  exact (add_le_add herr (hsum.trans (mul_le_mul_of_nonneg_right hsmall hx0.le))).trans_eq
    (by ring)

end ZeroSums

section PartialSummation

open Finset

private lemma sum_primes_succ (g : ℕ → ℂ) (n : ℕ) :
    ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, g p =
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, g p + if (n + 1).Prime then g (n + 1) else 0 := by
  rw [range_add_one (n := n + 1), filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp), add_comm]
  · rw [add_zero]

/-- Summation by parts from `y` to `x` for natural numbers `2 ≤ y ≤ x`, for a sum over primes
against the weight `1 / log`. -/
private lemma prime_sum_abel (a : ℕ → ℂ) {y x : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∑ p ∈ (range (x + 1)).filter Nat.Prime, a p =
      ∑ p ∈ (range (y + 1)).filter Nat.Prime, a p
      + (∑ p ∈ (range (x + 1)).filter Nat.Prime, a p * Real.log p) / (Real.log x : ℂ)
      - (∑ p ∈ (range (y + 1)).filter Nat.Prime, a p * Real.log p) / (Real.log y : ℂ)
      + ∑ k ∈ Ico y x, (∑ p ∈ (range (k + 1)).filter Nat.Prime, a p * Real.log p) *
          (((Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
  induction x, hyx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hy.trans hx
    have hL : (Real.log ((x : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    have hL0 : (Real.log (x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    rw [sum_Ico_succ_top hx, sum_primes_succ, sum_primes_succ, ih]
    push_cast
    split_ifs with hp
    · field_simp
      ring
    · field_simp
      ring

private lemma norm_prime_sum_le (a : ℕ → ℂ) {y x : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, a p‖ ≤
      ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a p‖
      + ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, a p * Real.log p‖ / Real.log x
      + ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a p * Real.log p‖ / Real.log y
      + ∑ k ∈ Ico y x, ‖∑ p ∈ (range (k + 1)).filter Nat.Prime, a p * Real.log p‖ *
          ((Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) := by
  have hlog (n : ℕ) : ‖(Real.log n : ℂ)‖ = Real.log n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  rw [prime_sum_abel a hy hyx]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_)
  · rw [norm_div, hlog]
  · rw [norm_div, hlog]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1.trans' hy
    have h1 : 0 < Real.log k := Real.log_pos (by linarith)
    have h2 : Real.log k ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (inv_anti₀ h1 h2))]

private lemma sum_norm_prime_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ) {y x : ℕ}
    (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∑ i ∈ s, ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, a i p‖ ≤
      ∑ i ∈ s, ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a i p‖
      + (∑ i ∈ s, ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, a i p * Real.log p‖) / Real.log x
      + (∑ i ∈ s, ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a i p * Real.log p‖) / Real.log y
      + ∑ k ∈ Ico y x, (∑ i ∈ s, ‖∑ p ∈ (range (k + 1)).filter Nat.Prime, a i p * Real.log p‖) *
          ((Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) := by
  refine (sum_le_sum fun i _ => norm_prime_sum_le (a i) hy hyx).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_comm (s := s)]
  simp only [div_eq_mul_inv, sum_mul]

private lemma sum_Ico_log_inv {y x : ℕ} (h : y ≤ x) :
    ∑ k ∈ Ico y x, ((Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) =
      (Real.log y)⁻¹ - (Real.log x)⁻¹ := by
  have h' := Finset.sum_Ico_sub (fun k : ℕ => (Real.log k)⁻¹) h
  push_cast at h'
  rw [← neg_sub (Real.log x)⁻¹, ← h', ← Finset.sum_neg_distrib]
  simp

private lemma sum_prime_sum_le_of_theta {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    (ha : ∀ i ∈ s, ∀ p, ‖a i p‖ ≤ 1) {ε T : ℝ} {x : ℕ} (hε : 0 < ε) (hT16 : 16 ≤ T)
    (hcard : (s.card : ℝ) ≤ T) (hlogT : 4 * Real.log x ≤ ε * T)
    (hyT : T * T ≤ (Nat.sqrt x : ℝ))
    (hS : ∀ k : ℕ, Nat.sqrt x ≤ k → k ≤ x →
      ∑ i ∈ s, ‖∑ p ∈ (range (k + 1)).filter Nat.Prime, a i p * Real.log p‖ ≤ ε / 18 * k) :
    ∑ i ∈ s, ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, a i p‖ ≤ ε * x / Real.log x := by
  set y := Nat.sqrt x with hy_def
  have hyy : (y : ℝ) * y ≤ x := by exact_mod_cast Nat.sqrt_le x
  have hxy : (x : ℝ) < ((y : ℝ) + 1) * ((y : ℝ) + 1) := by exact_mod_cast Nat.lt_succ_sqrt x
  have hT0 : 0 < T := by linarith
  have hy16 : (16 : ℝ) ≤ y := by nlinarith
  have hy2 : 2 ≤ y := by exact_mod_cast (show (2 : ℝ) ≤ y by linarith)
  have hyx : y ≤ x := Nat.sqrt_le_self x
  have hx0 : (0 : ℝ) < x := by nlinarith
  have hlogx : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog4 : Real.log x ≤ 4 * Real.log y := by
    have ha : 16 * (y : ℝ) ≤ y * y := by nlinarith
    have hb : (16 * (y : ℝ)) * (16 * y) ≤ (y * y) * (y * y) :=
      mul_le_mul ha ha (by positivity) (by positivity)
    have h1 : (x : ℝ) ≤ (y : ℝ) ^ 4 := by nlinarith
    calc Real.log x ≤ Real.log ((y : ℝ) ^ 4) := Real.log_le_log hx0 h1
      _ = 4 * Real.log y := by rw [Real.log_pow]; norm_num
  have hinv : (Real.log y)⁻¹ ≤ 4 * (Real.log x)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, ← div_eq_mul_one_div, div_le_div_iff₀ hlogy hlogx]
    linarith
  have hone (i : ι) (hi : i ∈ s) :
      ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a i p‖ ≤ (y : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun p _ => ha i hi p).trans ?_
    rw [nsmul_eq_mul, mul_one]
    have := card_filter_le (range (y + 1)) Nat.Prime
    rw [card_range] at this
    exact_mod_cast this
  have hA : ∑ i ∈ s, ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a i p‖ ≤ T * ((y : ℝ) + 1) := by
    refine (sum_le_card_nsmul _ _ _ fun i hi => hone i hi).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  set U := ε * x / Real.log x with hU
  have hA' : T * ((y : ℝ) + 1) ≤ U / 2 := by
    rw [hU, div_div, le_div_iff₀ (by positivity)]
    have ha : T * ((y : ℝ) + 1) * (Real.log x * 2) ≤ T * ((y : ℝ) + 1) * (ε * T / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hb : T * ((y : ℝ) + 1) * (ε * T / 2) ≤ ε * (T * T * y) := by
      nlinarith [mul_nonneg (mul_nonneg hε.le (mul_self_nonneg T))
        (show (0 : ℝ) ≤ y - 1 by linarith)]
    have hc : ε * (T * T * y) ≤ ε * x :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    linarith
  have hw (k : ℕ) (hk : k ∈ Ico y x) :
      0 ≤ (Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹ := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hy2.trans (mem_Ico.mp hk).1
    have h1 : 0 < Real.log k := Real.log_pos (by linarith)
    exact sub_nonneg.mpr (inv_anti₀ h1 (Real.log_le_log (by linarith) (by linarith)))
  have hD : ∑ k ∈ Ico y x, (∑ i ∈ s,
      ‖∑ p ∈ (range (k + 1)).filter Nat.Prime, a i p * Real.log p‖) *
        ((Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) ≤ 4 / 18 * U := by
    calc _ ≤ ∑ k ∈ Ico y x, ε / 18 * x * ((Real.log k)⁻¹ - (Real.log ((k : ℝ) + 1))⁻¹) :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ((hS k (mem_Ico.mp hk).1
            (mem_Ico.mp hk).2.le).trans (by gcongr; exact_mod_cast (mem_Ico.mp hk).2.le))
            (hw k hk)
      _ = ε / 18 * x * ((Real.log y)⁻¹ - (Real.log x)⁻¹) := by
          rw [← mul_sum, sum_Ico_log_inv hyx]
      _ ≤ ε / 18 * x * (Real.log y)⁻¹ := by
          gcongr
          linarith [inv_pos.mpr hlogx]
      _ ≤ ε / 18 * x * (4 * (Real.log x)⁻¹) := by gcongr
      _ = 4 / 18 * U := by rw [hU]; ring
  have hB : (∑ i ∈ s, ‖∑ p ∈ (range (x + 1)).filter Nat.Prime, a i p * Real.log p‖) /
      Real.log x ≤ 1 / 18 * U :=
    (div_le_div_of_nonneg_right (hS x hyx le_rfl) hlogx.le).trans (le_of_eq (by rw [hU]; ring))
  have hyx' : ε / 18 * (y : ℝ) ≤ ε / 18 * x := by gcongr
  have hC : (∑ i ∈ s, ‖∑ p ∈ (range (y + 1)).filter Nat.Prime, a i p * Real.log p‖) /
      Real.log y ≤ 4 / 18 * U := by
    refine (div_le_div_of_nonneg_right ((hS y le_rfl hyx).trans hyx') hlogy.le).trans ?_
    calc ε / 18 * (x : ℝ) / Real.log y = ε / 18 * x * (Real.log y)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ε / 18 * x * (4 * (Real.log x)⁻¹) := by gcongr
      _ = 4 / 18 * U := by rw [hU]; ring
  have := sum_norm_prime_sum_le s a hy2 hyx
  linarith

end PartialSummation

open scoped Classical in
/-- **Character sums over primes for prime moduli, with at most one exceptional modulus.** For
every `ε > 0` there is `B ≥ 1` such that for every real `K` and every large enough real `T` there
is a natural number `r₁` with this property: for every prime `r ≤ T` other than `r₁` and every
natural number `x` with `T ^ B ≤ x ≤ T ^ K`, the sum over the nontrivial Dirichlet characters `χ`
modulo `r` of `‖∑_{p ≤ x, p prime} χ(p)‖` is at most `ε x / log x`. -/
private theorem char_prime_sum_small (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℝ, ∀ᶠ T : ℝ in atTop, ∃ r₁ : ℕ, ∀ r : ℕ, r.Prime → (r : ℝ) ≤ T →
      r ≠ r₁ → ∀ x : ℕ, T ^ B ≤ (x : ℝ) → (x : ℝ) ≤ T ^ K →
        ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
          ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, χ p‖ ≤ ε * x / Real.log x := by
  obtain ⟨B₀, hB₀, h⟩ := char_theta_sum_small (ε / 18) (by positivity)
  refine ⟨2 * B₀ + 4, by linarith, fun K => ?_⟩
  have hK : 0 < 4 * max K 1 := by positivity
  have hev : ∀ᶠ T : ℝ in atTop, 4 * max K 1 * Real.log T ≤ ε * T := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (show 0 < ε / (4 * max K 1) by positivity),
      eventually_ge_atTop 1] with T hT hT1
    rw [Real.norm_of_nonneg (Real.log_nonneg hT1), id, Real.norm_of_nonneg (by linarith)] at hT
    calc 4 * max K 1 * Real.log T ≤ 4 * max K 1 * (ε / (4 * max K 1) * T) := by gcongr
      _ = ε * T := by field_simp
  filter_upwards [h K, hev, eventually_ge_atTop 16] with T hT hTlog hT16
  obtain ⟨r₁, hr₁⟩ := hT
  refine ⟨r₁, fun r hr hrT hne x hx1 hx2 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTB0 : 0 < T ^ B₀ := Real.rpow_pos_of_pos hT0 B₀
  have hTB1 : T ≤ T ^ B₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hT1 hB₀
    rwa [Real.rpow_one] at this
  have hxy : (x : ℝ) < ((Nat.sqrt x : ℝ) + 1) * ((Nat.sqrt x : ℝ) + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt x
  have hTB : T ^ B₀ * T * T ≤ (Nat.sqrt x : ℝ) + 1 := by
    have h1 : (T ^ B₀ * T * T) * (T ^ B₀ * T * T) = T ^ (2 * B₀ + 4) := by
      rw [show 2 * B₀ + 4 = (B₀ + 1 + 1) + (B₀ + 1 + 1) by ring, Real.rpow_add hT0,
        Real.rpow_add_one hT0.ne', Real.rpow_add_one hT0.ne']
    by_contra hc
    have := mul_self_lt_mul_self (by positivity) (lt_of_not_ge hc)
    linarith
  have hyT : T * T ≤ (Nat.sqrt x : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hTB1 (by positivity : (0 : ℝ) ≤ T * T),
      mul_le_mul_of_nonneg_right hT16 (by positivity : (0 : ℝ) ≤ T * T)]
  have hyB : T ^ B₀ ≤ (Nat.sqrt x : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (256 : ℝ) ≤ T * T by nlinarith) hTB0.le]
  have hx0 : (0 : ℝ) < x := by
    have := Nat.sqrt_le x
    have h2 : (Nat.sqrt x : ℝ) * Nat.sqrt x ≤ x := by exact_mod_cast this
    nlinarith
  have hlogT : 4 * Real.log x ≤ ε * T := by
    have : Real.log x ≤ max K 1 * Real.log T := by
      calc Real.log x ≤ Real.log (T ^ K) := Real.log_le_log hx0 hx2
        _ = K * Real.log T := Real.log_rpow hT0 K
        _ ≤ max K 1 * Real.log T := by gcongr; exacts [Real.log_nonneg hT1, le_max_left K 1]
    linarith
  have hcard : (((@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1).card : ℝ)
      ≤ T := by
    have : NeZero r := ⟨hr.ne_zero⟩
    have h1 := Finset.card_erase_le
      (s := @Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)) (a := 1)
    have h2 : (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).card = r.totient := by
      rw [Finset.card_univ, @Fintype.card_eq_nat_card _ (Fintype.ofFinite _),
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r]
    have h3 : (((@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1).card : ℝ)
        ≤ r := by exact_mod_cast h1.trans (h2.trans_le (Nat.totient_le r))
    linarith
  have hS (k : ℕ) (hk1 : Nat.sqrt x ≤ k) (hk2 : k ≤ x) :=
    hr₁ r hr hrT hne k (hyB.trans (by exact_mod_cast hk1))
      ((by exact_mod_cast hk2 : (k : ℝ) ≤ x).trans hx2)
  exact sum_prime_sum_le_of_theta (ι := DirichletCharacter ℂ r)
    ((@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1)
    (fun (χ : DirichletCharacter ℂ r) (p : ℕ) => χ (p : ZMod r))
    (fun χ _ p => DirichletCharacter.norm_le_one χ _) hε hT16 hcard hlogT hyT hS

open scoped Classical in
/-- **Primes `p ≡ -1` modulo a small prime, with at most one exceptional modulus.** For every
`ε > 0` there is `B ≥ 1` such that for every real `K` and every large enough real `T` there is a
natural number `r₁` with this property: for every prime `r ≤ T` other than `r₁` and every natural
number `x` with `T ^ B ≤ x ≤ T ^ K`, the number of primes `p ≤ x` with `p ≡ -1 (mod r)` is at least
`(π(x) - ε x / log x - 1) / (r - 1)`. -/
theorem classCount_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K : ℝ, ∀ᶠ T : ℝ in atTop, ∃ r₁ : ℕ, ∀ r : ℕ, r.Prime → (r : ℝ) ≤ T →
      r ≠ r₁ → ∀ x : ℕ, T ^ B ≤ (x : ℝ) → (x : ℝ) ≤ T ^ K →
        ((x.primeCounting : ℝ) - ε * x / Real.log x - 1) / ((r : ℝ) - 1) ≤
          (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)).card : ℝ) := by
  obtain ⟨B, hB, h⟩ := char_prime_sum_small ε hε
  refine ⟨B, hB, fun K => (h K).mono fun T hT => ?_⟩
  obtain ⟨r₁, hr₁⟩ := hT
  refine ⟨r₁, fun r hr hrT hne x hx1 hx2 => ?_⟩
  have h1 := hr₁ r hr hrT hne x hx1 hx2
  have h2 := (abs_le.mp (classCount_sub_le r x hr)).1
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    linarith
  set S := ∑ χ ∈ (@Finset.univ (DirichletCharacter ℂ r) (Fintype.ofFinite _)).erase 1,
    ‖∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, χ p‖
  set c := (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Nat.ModEq r p (r - 1)).card : ℝ)
  have e : (x.primeCounting : ℝ) / ((r : ℝ) - 1) - ((r : ℝ) - 1)⁻¹ * (S + 1) =
      ((x.primeCounting : ℝ) - (S + 1)) / ((r : ℝ) - 1) := by ring
  have h3 : ((x.primeCounting : ℝ) - (S + 1)) / ((r : ℝ) - 1) ≤ c := by linarith
  rw [div_le_iff₀ hr1] at h3
  rw [div_le_iff₀ hr1]
  linarith

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
