/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import MathlibExt.NumberTheory.Amicable
import MathlibExt.NumberTheory.MonotoneCharacterSums
import MathlibExt.NumberTheory.PollackPomeranceSieve
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound

/-!
# Divisibility and large totients of divisor sums

For prime `p` and real `x ≥ exp p`, the count of positive `n ≤ x` with `p ∤ σ(n)` has a uniform
upper bound. We also bound the count with `φ(σ(n)) ≥ n / f(n)` for positive nondecreasing `f`
growing more slowly than the fourth iterated logarithm, and with `φ(σ(n)) ≥ c n` for fixed `c > 0`.

## References

* [A. B. Dixit and S. Bhattacharjee, *On the Distribution of φ(σ(n))* (Lemmas 1 and 3,
  Theorems 1 and 2, Corollary 1)][dixitBhattacharjee2024totientSigma].
* [P. Pollack and C. Pomerance, *Phi, primorials, and Poisson*
  (Lemma 3)][pollackPomerance2020primorials],
  as quoted in Lemma 1 of Dixit and Bhattacharjee.
-/

noncomputable section

namespace MetaMathlibExt.card_not_dvd_sigma_le

open Finset Real

-- The difference between the harmonic and Lambert weights is decreasing from at most one.
private def remWeight (t : ℝ) := t⁻¹ - (exp t - 1)⁻¹

private lemma remWeight_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ remWeight t := by
  apply sub_nonneg.mpr (inv_anti₀ ht _)
  linarith only [add_one_le_exp t]

private lemma remWeight_le_one {t : ℝ} (ht : 0 < t) : remWeight t ≤ 1 := by
  have hE := exp_pos t
  have hD : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) hE.le
  rw [exp_neg, inv_mul_cancel₀ hE.ne'] at h
  unfold remWeight
  field_simp
  linarith

private lemma remWeight_antitone : AntitoneOn remWeight (Set.Ioi 0) := by
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt remWeight
      (-(t ^ 2)⁻¹ - -exp t / (exp t - 1) ^ 2) t :=
    (hasDerivAt_inv ht.ne').sub (((hasDerivAt_exp t).sub_const 1).inv
      (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne')
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun _ ht => (hd ht).continuousAt.continuousWithinAt)
    (fun _ ht => (hd (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  · intro t ht
    have ht : 0 < t := interior_subset ht
    have hD := (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne'
    rw [(hd ht).deriv]
    have hs := self_le_sinh_iff.mpr (show 0 ≤ t / 2 by linarith)
    rw [sinh_eq, exp_neg] at hs
    have he := exp_pos (t / 2)
    have heq : exp t = exp (t / 2) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hs he.le
    have hbound : t * exp (t / 2) ≤ exp t - 1 := by
      rw [heq]; field_simp at hmul; linarith
    have hp := pow_le_pow_left₀ (mul_nonneg ht.le he.le) hbound 2
    rw [mul_pow, ← heq] at hp
    rw [sub_nonpos, neg_div, neg_le_neg_iff, ← one_div]
    exact (div_le_div_iff₀ (sq_pos_of_ne_zero hD) (sq_pos_of_pos ht)).mpr (by linarith only [hp])

-- Group a bounded Lambert series by the product of its two indices.
private lemma lambert_group (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    HasSum (fun n : ℕ+ => (∑ d ∈ n.val.divisors, a d) * r ^ n.val)
      (∑' d : ℕ+, a d * (r ^ d.val / (1 - r ^ d.val))) := by
  let f (z : ℕ+ × ℕ+) := a z.1 * r ^ (z.1.val * z.2.val)
  have hbase := summable_prod_mul_pow 0 (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])
  have hb : Summable (fun z : ℕ+ × ℕ+ => r ^ (z.1.val * z.2.val)) := by simpa using hbase
  have hf : Summable f := .of_norm_bounded hb fun z => by
    dsimp only [f]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hr.le _)]
    exact mul_le_of_le_one_left (pow_nonneg hr.le _) (ha _)
  have hs := sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  have hsum := hs.hasSum.sigma (fun n => hasSum_fintype _)
  have hright : ∑' z, f z = ∑' d : ℕ+, a d * (r ^ d.val / (1 - r ^ d.val)) := by
    rw [hf.tsum_prod]
    apply tsum_congr
    intro d
    dsimp only [f]
    rw [tsum_mul_left]
    congr 1
    let v := r ^ d.val
    have hv : ‖v‖ < 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg hr.le _)]
      exact pow_lt_one₀ hr.le hr1 d.2.ne'
    rw [show (fun c : ℕ+ => r ^ (d.val * c.val)) = (fun c : ℕ+ => v ^ c.val) by
      funext c; exact pow_mul .., tsum_pnat_eq_tsum_succ]
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_norm_lt_one hv, div_eq_mul_inv]
    rfl
  rw [← hright, ← sigmaAntidiagonalEquivProd.tsum_eq f]
  apply hsum.congr_fun
  intro n
  change (∑ d ∈ n.val.divisors, a d) * r ^ n.val =
    ∑ b : n.val.divisorsAntidiagonal, a b.1.1 * r ^ (b.1.1 * b.1.2)
  rw [Finset.sum_coe_sort n.val.divisorsAntidiagonal (fun b => a b.1 * r ^ (b.1 * b.2)),
    Nat.sum_divisorsAntidiagonal (fun i j => a i * r ^ (i * j)), Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

private lemma geom_nonneg {a : ℝ} (ha : |a| ≤ 1) (k : ℕ) :
    0 ≤ ∑ i ∈ range (k + 1), a ^ i := by
  apply le_of_not_gt
  intro h
  have hneg := ((geom_sum_neg_iff (Nat.succ_ne_zero k)).mp h).2
  linarith only [hneg, (abs_le.mp ha).1]

private lemma geom_even_lower {a : ℝ} (ha : |a| ≤ 1) (k : ℕ) :
    1 / 2 ≤ ∑ i ∈ range (2 * k + 1), a ^ i := by
  by_cases h : 0 ≤ a
  · have hh := single_le_sum (f := fun i => a ^ i) (fun _ _ => pow_nonneg h _)
      (show 0 ∈ range (2 * k + 1) by simp)
    simpa using (show 1 / 2 ≤ a ^ 0 by norm_num).trans hh
  have hpow := (show Odd (2 * k + 1) from ⟨k, rfl⟩).pow_nonpos (le_of_not_ge h)
  have hprod := geom_sum_mul_neg a (2 * k + 1)
  have hnon := geom_nonneg ha (2 * k)
  have hlo := (abs_le.mp ha).1
  linarith only [hprod, hpow, mul_le_mul_of_nonneg_left (show 1 - a ≤ 2 by linarith) hnon]

-- At each power of four the divisor weight is at least one half. All other weights are nonnegative.
private lemma lambert_lower (a : ℕ →* ℝ) (ha0 : a 0 = 0) (ha : ∀ n, |a n| ≤ 1)
    (m : ℕ) (X : ℝ) (hX : (4 : ℝ) ^ m ≤ X) :
    (m : ℝ) / (2 * exp 1) ≤ ∑' d : ℕ+,
      a d * (exp (-(d : ℝ) / X) / (1 - exp (-(d : ℝ) / X))) := by
  let r := exp (-(1 / X))
  have hx := (pow_pos (by norm_num : (0 : ℝ) < 4) m).trans_le hX
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hx))
  have hexp (d : ℕ) : r ^ d = exp (-(d : ℝ) / X) := by
    rw [← exp_nat_mul]; congr 1; ring
  let g : ArithmeticFunction ℝ := ⟨a, ha0⟩
  let f := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * g
  have hg : g.IsMultiplicative := ⟨a.map_one, fun _ => a.map_mul _ _⟩
  have hf : f.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.mul hg
  have heq (n : ℕ) : f n = ∑ d ∈ n.divisors, a d := ArithmeticFunction.coe_zeta_mul_apply
  have hpf {p : ℕ} (hp : p.Prime) (k : ℕ) : f (p ^ k) = ∑ i ∈ range (k + 1), (a p) ^ i := by
    simp only [heq, Nat.sum_divisors_prime_pow hp, map_pow]
  have hnn (n : ℕ+) : 0 ≤ f n.val := by
    refine le_trans ?_ (hf.multiplicative_factorization f (n := n.val) n.2.ne').ge
    apply prod_nonneg
    intro p hp
    exact (geom_nonneg (ha p) _).trans_eq (hpf (Nat.prime_of_mem_primeFactors hp) _).symm
  let idx (k : ℕ) : ℕ+ := ⟨4 ^ k, pow_pos (by decide) _⟩
  have hinj : Function.Injective idx := fun k l h =>
    Nat.pow_right_injective (a := 4) (by decide) (congrArg PNat.val h)
  let w (n : ℕ+) := f n.val * r ^ n.val
  have hs := lambert_group a ha hr hr1
  simp only [← heq] at hs
  have hpoint (k : ℕ) (hk : k ∈ range m) : 1 / (2 * exp 1) ≤ w (idx k) := by
    have hf' : 1 / 2 ≤ f ((idx k).val) := by
      change _ ≤ f (4 ^ k)
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, hpf Nat.prime_two]
      exact geom_even_lower (ha _) _
    have hkx : (((idx k).val : ℕ) : ℝ) ≤ X := by
      change ((4 ^ k : ℕ) : ℝ) ≤ X
      push_cast
      exact (pow_le_pow_right₀ (by norm_num) (mem_range.mp hk).le).trans hX
    have hr' : exp (-1) ≤ r ^ (idx k).val := by
      rw [hexp, exp_le_exp, le_div_iff₀ hx]; linarith
    simpa only [w, exp_neg, one_div, mul_inv_rev, mul_comm] using
      mul_le_mul hf' hr' (exp_pos _).le (hnn _)
  have hbound : ∑ k ∈ range m, w (idx k) ≤ ∑' n : ℕ+, w n := by
    rw [← sum_image hinj.injOn]
    exact hs.summable.sum_le_tsum _ fun n _ => mul_nonneg (hnn n) (pow_nonneg hr.le _)
  rw [show (∑' n : ℕ+, w n) = _ from hs.tsum_eq] at hbound
  simp_rw [hexp] at hbound
  have hh := (sum_le_sum hpoint).trans hbound
  rwa [sum_const, card_range, nsmul_eq_mul, ← div_eq_mul_one_div] at hh

open Complex Filter
open scoped Topology

private lemma weighted_char_lower {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1)
    (v : ℕ → ℝ) (hn : ∀ n, 1 ≤ n → 0 ≤ v n) (hm : AntitoneOn v (Set.Ici 1))
    (hS : Summable (fun n : ℕ+ => v n * (χ n.val).re)) :
    -((q : ℝ) * v 1) ≤ ∑' n : ℕ+, v n * (χ n.val).re := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n => v n * (χ n).re)]
  have hS' := (summable_pnat_iff_summable_succ (f := fun n => v n * (χ n).re)).mp hS
  apply ge_of_tendsto' (hS'.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  intro N
  have h := DirichletCharacter.norm_sum_monotone_weights hc v 1 N <| Or.inr
    (hm.mono fun _ h => h.1)
  have hv := hm (a := 1) (b := 1 + N) (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by omega)) (by omega)
  rw [abs_of_nonneg (hn _ (by omega)), abs_of_nonpos (sub_nonpos.mpr hv)] at h
  have hh := (Complex.abs_re_le_norm _).trans h
  rw [Complex.re_sum] at hh
  simp only [smul_re, smul_eq_mul, Nat.add_comm 1] at hh
  rw [show v (N + 1) + -(v (N + 1) - v 1) = v 1 by ring] at hh
  exact (abs_le.mp hh).1

-- Compare the weighted Lambert series with X times the L-series. Monotonicity bounds
-- their difference by the modulus, while powers of four give a lower bound exceeding it.
private lemma quadratic_lower {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hc : χ ≠ 1) (hquad : χ ^ 2 = 1) {s : ℝ} (hs : 1 < s) :
    ((4 : ℝ) ^ (8 * q + 8))⁻¹ ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
  let m := 8 * q + 8
  let X := (4 : ℝ) ^ m
  have hX : 0 < X := by positivity
  let u (n : ℕ) := (n : ℝ) ^ (1 - s)
  let ch (n : ℕ) := (χ n).re
  have hi (n : ℕ) : (χ n).im = 0 := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hquad (n : ZMod q) with h | h | h <;> simp [h]
  let a : ℕ →* ℝ :=
    { toFun := fun n => ch n * u n
      map_one' := by simp [ch, u]
      map_mul' := fun i j => by
        simp only [ch, u, Nat.cast_mul, map_mul, mul_re, hi, zero_mul, sub_zero,
          Real.mul_rpow (Nat.cast_nonneg i) (Nat.cast_nonneg j)]
        ring }
  have hch (n : ℕ) : |ch n| ≤ 1 := (abs_re_le_norm _).trans (χ.norm_le_one _)
  have hu (n : ℕ+) : u n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast n.2) (by linarith)
  have ha0 : a 0 = 0 := by simp [a, u, Real.zero_rpow (by linarith : 1 - s ≠ 0)]
  have ha (n : ℕ) : |a n| ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | h
    · simp [ha0]
    change |ch n * u n| ≤ 1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hch n)).trans
      (hu ⟨n, Nat.pos_of_ne_zero h⟩)
  let K (n : ℕ) := Real.exp (-(n : ℝ) / X) / (1 - Real.exp (-(n : ℝ) / X))
  have hK (n : ℕ+) : K n = (Real.exp ((n : ℝ) / X) - 1)⁻¹ := by
    have hn : 0 < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.2
    dsimp only [K]
    rw [neg_div, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hn hX))).ne']
  have hK0 (n : ℕ+) : 0 ≤ K n := by
    rw [hK]; exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  let v (n : ℕ) := u n * remWeight ((n : ℝ) / X)
  have hvnon (n : ℕ) (hn : 1 ≤ n) : 0 ≤ v n := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (remWeight_nonneg (div_pos (Nat.cast_pos.mpr hn) hX))
  have hvanti : AntitoneOn v (Set.Ici 1) := by
    intro i hi j hj hij
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr hij) (by linarith)
    · exact remWeight_antitone (div_pos (Nat.cast_pos.mpr hi) hX) (div_pos (Nat.cast_pos.mpr hj) hX)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hX.le)
    · exact remWeight_nonneg (div_pos (Nat.cast_pos.mpr hj) hX)
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow (n : ℕ+) : u n * (((n : ℕ) : ℝ))⁻¹ = ((n : ℕ) : ℝ) ^ (-s) := by
    dsimp only [u]
    rw [show -s = (1 - s) + (-1) by ring, Real.rpow_add (x := ((n : ℕ) : ℝ))
      (Nat.cast_pos.mpr n.2), Real.rpow_neg_one]
  have hsplit (n : ℕ+) : u n * K n + v n = X * ((n : ℕ) : ℝ) ^ (-s) := by
    rw [← hpow, hK]; dsimp only [v, remWeight]; rw [inv_div, div_eq_mul_inv]; ring
  let major (n : ℕ+) := X * ((n : ℕ) : ℝ) ^ (-s)
  have hmajor : Summable major := ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)).subtype
    (fun n : ℕ => 0 < n)).mul_left X
  have hward : Summable (fun n : ℕ+ => v n * ch n) := .of_norm_bounded hmajor fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hvnon n.val n.2)]
    exact (mul_le_of_le_one_right (hvnon _ n.2) (hch n)).trans
      ((le_add_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hK0 n))).trans_eq (hsplit n))
  have hLam : Summable (fun n : ℕ+ => a n * K n) := .of_norm_bounded hmajor fun n => by
    change ‖ch n * u n * K n‖ ≤ _
    rw [Real.norm_eq_abs, mul_assoc, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hK0 n))]
    exact (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hK0 n))
      (hch n)).trans ((le_add_of_nonneg_right (hvnon n n.2)).trans_eq (hsplit n))
  have hLS := χ.LSeriesSummable_of_one_lt_re (show 1 < (s : ℂ).re by simpa only [ofReal_re])
  have hval : (LSeries (fun n : ℕ => χ n) (s : ℂ)).re =
      ∑' n : ℕ+, ch n * ((n : ℕ) : ℝ) ^ (-s) := by
    rw [LSeries, Complex.re_tsum hLS, tsum_pnat_eq_tsum_succ (f := fun n => ch n * (n : ℝ) ^ (-s))]
    rw [show (∑' n, (LSeries.term (fun n : ℕ => χ n) (s : ℂ) n).re) = _ from
      (hasSum_re hLS.hasSum).summable.tsum_eq_zero_add]
    simp only [LSeries.term_zero, zero_re, zero_add]
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg,
      ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp [ch, mul_re]
  have htotal : (∑' n : ℕ+, a n * K n) + ∑' n : ℕ+, v n * ch n =
      X * (LSeries (fun n : ℕ => χ n) (s : ℂ)).re := by
    rw [hval, ← tsum_mul_left, ← hLam.tsum_add hward]
    apply tsum_congr
    intro n
    change ch n * u n * K n + v n * ch n = _
    linear_combination (ch n) * hsplit n
  have hlow := lambert_lower a ha0 ha m X le_rfl
  change _ ≤ ∑' d : ℕ+, a d * K d at hlow
  have hlow' := weighted_char_lower hc v hvnon hvanti hward
  have hvone : v 1 ≤ 1 := by
    simpa [v, u] using remWeight_le_one (t := 1 / X) (by positivity)
  have hm : (q : ℝ) + 1 ≤ (m : ℝ) / (2 * Real.exp 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [m]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (show 0 ≤ (q : ℝ) + 1 by positivity), Nat.cast_nonneg (α := ℝ) q]
  change X⁻¹ ≤ _
  rw [inv_eq_one_div, div_le_iff₀ hX]
  have hre := (le_abs_self _).trans (Complex.abs_re_le_norm (LSeries (fun n : ℕ => χ n) (s : ℂ)))
  nlinarith only [hm, htotal, hlow, hlow', mul_le_mul_of_nonneg_left hvone (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left hre hX.le]

end MetaMathlibExt.card_not_dvd_sigma_le

end

open Filter Finset Complex MeasureTheory Asymptotics
open scoped Topology

noncomputable section

namespace MetaMathlibExt.card_totient_sigma_ge_div_isBigO

/-- The sum of a nonprincipal character over an initial interval has norm at most its modulus. -/
public lemma char_partial_sums {q : ℕ} [NeZero q] [Fact (1 < q)] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Icc 1 n, χ k‖ ≤ q := by
  have hperiod (i j : ℕ) : χ (↑(q * i + j) : ZMod q) = χ j := by
    simp
  have hsum : ∑ k ∈ range q, χ k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (ZMod.finEquiv q) _ _ (by
      intro i
      apply congrArg (fun j : ZMod q => χ j)
      have hv : ((ZMod.finEquiv q) i).val = i.val := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
        rfl
      exact hv ▸ ZMod.natCast_zmod_val ((ZMod.finEquiv q) i))).trans
      (MulChar.sum_eq_zero_of_ne_one hχ)
  have hblocks (a : ℕ) : ∑ k ∈ range (q * a), χ k = 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      simp only [Nat.mul_succ, sum_range_add, ih, hperiod, hsum, add_zero]
  have heq : ∑ k ∈ Icc 1 n, χ k = ∑ k ∈ range (n + 1), χ k := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.cast_zero, MulChar.map_zero, add_zero, Nat.add_comm 1]
  rw [heq, ← Nat.div_add_mod (n + 1) q, sum_range_add, hblocks, zero_add]
  -- The shifted remainder has fewer than q terms, each of norm at most one.
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => χ.norm_le_one _)).trans (by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.mod_lt (n + 1) q.pos_of_neZero).le))

private lemma char_integral {q : ℕ} [NeZero q] [Fact (1 < q)] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    LSeries (fun n : ℕ => χ n) (s : ℂ) =
      ∫ t : ℝ in Set.Ioi 1,
        (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * ((s * t ^ (-(s + 1)) : ℝ) : ℂ) := by
  have hb : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k) =O[atTop] (fun n ↦ (n : ℝ) ^ (0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound q (Eventually.of_forall fun n ↦
      by simpa using char_partial_sums χ hχ n)
  rw [LSeries_eq_mul_integral _ (r := 0) le_rfl (by simpa using zero_lt_one.trans hs)
    (χ.LSeriesSummable_of_one_lt_re (by simpa)) hb, ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans (le_of_lt ht)
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0]
  push_cast
  ring

/-- The level bounds the norm of a nonprincipal character series on the real ray above one. -/
public lemma norm_char_series_le {q : ℕ} [NeZero q] [Fact (1 < q)] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ ≤ q := by
  rw [char_integral χ hχ hs]
  have hi := (integrableOn_Ioi_rpow_of_lt (show -(s + 1) < -1 by linarith)
    (show (0 : ℝ) < 1 by norm_num)).const_mul ((q : ℝ) * s)
  have hb := norm_integral_le_of_norm_le (f := fun t : ℝ =>
    (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * ((s * t ^ (-(s + 1)) : ℝ) : ℂ)) hi
    (ae_restrict_mem (μ := volume) measurableSet_Ioi |>.mono fun t ht => by
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_right (char_partial_sums χ hχ _) (by positivity))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
    Real.one_rpow] at hb
  convert hb using 1
  field_simp [show s ≠ 0 by linarith]
  ring

/-- A Lipschitz estimate on the real ray, uniform in the nonprincipal character. -/
public lemma norm_char_series_sub_le {q : ℕ} [NeZero q] [Fact (1 < q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u) :
    ‖LSeries (fun n : ℕ => χ n) (s : ℂ) - LSeries (fun n : ℕ => χ n) (u : ℂ)‖ ≤
      2 * q * (u - s) := by
  have hu := hs.trans_le hsu
  let A (c t : ℝ) := t ^ (-(c + 1))
  have hA {c : ℝ} (hc : 1 < c) : IntegrableOn (A c) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hval {c : ℝ} (hc : 1 < c) : ∫ t in Set.Ioi 1, A c t = c⁻¹ := by
    simp only [A, integral_Ioi_rpow_of_lt (show -(c + 1) < -1 by linarith) zero_lt_one,
      Real.one_rpow]
    rw [show -(c + 1) + 1 = -c by ring]
    simp
  let S (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, χ k
  have hS : Measurable S := (Measurable.of_discrete : Measurable
    (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k)).comp Nat.measurable_floor
  have hkernel {c : ℝ} (hc : 1 < c) :
      IntegrableOn (fun t ↦ S t * ((c * A c t : ℝ) : ℂ)) (Set.Ioi 1) := by
    refine ((hA hc).const_mul ((q : ℝ) * c)).mono' ?_ ?_
    · exact (hS.mul (Complex.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by dsimp [A]; positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_right (char_partial_sums χ hχ _) (by dsimp [A]; positivity)
  rw [char_integral χ hχ hs, char_integral χ hχ hu]
  change ‖(∫ t in Set.Ioi 1, S t * ((s * A s t : ℝ) : ℂ)) -
    (∫ t in Set.Ioi 1, S t * ((u * A u t : ℝ) : ℂ))‖ ≤ _
  rw [← integral_sub (hkernel hs) (hkernel hu)]
  have hupper := norm_integral_le_of_norm_le
    ((((hA hu).const_mul (u - s)).add (((hA hs).sub (hA hu)).const_mul s)).const_mul (q : ℝ))
    (f := fun t ↦ S t * ((s * A s t : ℝ) : ℂ) - S t * ((u * A u t : ℝ) : ℂ))
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := (show t ∈ Set.Ioi (1 : ℝ) from ht).le
      have hBA : A u t ≤ A s t := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have h₁ : 0 ≤ s * (A s t - A u t) := by
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hBA)
      have h₂ : 0 ≤ (u - s) * A u t := by
        exact mul_nonneg (sub_nonneg.mpr hsu) (Real.rpow_nonneg (by linarith) _)
      rw [← mul_sub, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs,
        show s * A s t - u * A u t = s * (A s t - A u t) - (u - s) * A u t by ring]
      exact (mul_le_mul (char_partial_sums χ hχ _) ((abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; simp only [Pi.add_apply, Pi.sub_apply]; ring))
        (abs_nonneg _) (Nat.cast_nonneg q)))
  refine hupper.trans ?_
  rw [integral_const_mul]
  let B t := (u - s) * A u t
  let C t := s * (A s t - A u t)
  change (q : ℝ) * (∫ t in Set.Ioi 1, (B + C) t) ≤ _
  have hInt : (∫ t in Set.Ioi 1, (B + C) t) =
      (u - s) * u⁻¹ + s * (s⁻¹ - u⁻¹) := calc
    _ = (∫ t in Set.Ioi 1, B t) + (∫ t in Set.Ioi 1, C t) :=
      integral_add ((hA hu).const_mul (u - s)) (((hA hs).sub (hA hu)).const_mul s)
    _ = _ := by
      change (∫ t in Set.Ioi 1, (u - s) * A u t) +
        (∫ t in Set.Ioi 1, s * (A s - A u) t) = _
      rw [integral_const_mul, integral_const_mul]
      rw [show (∫ t in Set.Ioi 1, (A s - A u) t) =
        (∫ t in Set.Ioi 1, A s t) - (∫ t in Set.Ioi 1, A u t) from integral_sub (hA hs) (hA hu)]
      rw [hval hs, hval hu]
  rw [hInt]
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by linarith
  have heq : (u - s) * u⁻¹ + s * (s⁻¹ - u⁻¹) = 2 * (u - s) * u⁻¹ := by
    field_simp
    ring
  rw [heq]
  calc
    (q : ℝ) * (2 * (u - s) * u⁻¹) ≤ q * (2 * (u - s) * 1) := by
      gcongr
      exact inv_le_one_of_one_le₀ hu.le
    _ = _ := by ring

/-- Integral-test bounds on the real zeta series. -/
public lemma zeta_sum_bounds {s : ℝ} (hs : 1 < s) :
    (s - 1)⁻¹ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) ∧
      ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + (s - 1)⁻¹ := by
  have hsneg : -s < -1 := by linarith
  have hS := Real.summable_nat_rpow.mpr hsneg
  have ha : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ha) hab (by linarith)
  have hI := integrableOn_Ioi_rpow_of_lt hsneg zero_lt_one
  have hIval : ∫ x in Set.Ioi 1, x ^ (-s) = (s - 1)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt hsneg zero_lt_one, Real.one_rpow,
      show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, one_div]
  have hano : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one] using ha
  have hnon (t : ℝ) (ht : t ∈ Set.Ioi ((1 : ℕ) : ℝ)) : 0 ≤ t ^ (-s) :=
    Real.rpow_nonneg (zero_le_one.trans (le_of_lt (by simpa only [Nat.cast_one, Set.mem_Ioi]
      using ht))) _
  have hI' : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one] using hI
  have hlo := AntitoneOn.integral_le_tsum_comp_add 1 hano hS hnon
  have hup := AntitoneOn.tsum_comp_add_le_integral 1 hano hI' hnon
  rw [Nat.cast_one, hIval] at hlo hup
  have hlo' : (s - 1)⁻¹ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) := hlo
  have hup' : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s) ≤ (s - 1)⁻¹ := hup
  have hz : (0 : ℝ) ^ (-s) = 0 := Real.zero_rpow (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hS.tsum_eq_zero_add, Nat.cast_zero, hz, zero_add]
    exact hlo'
  · rw [← hS.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_succ]
    simpa only [sum_range_zero, Nat.cast_zero, hz, Nat.cast_one, Real.one_rpow, zero_add]
      using add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hup'

/-- The real zeta series majorizes the norm of any character series. -/
public lemma norm_series_le_zeta_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℝ} (hs : 1 < s) :
    ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have hb (n : ℕ) : ‖LSeries.term (fun n : ℕ => χ n) (s : ℂ) n‖ ≤ (n : ℝ) ^ (-s) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
    rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← cpow_neg, norm_mul,
      norm_natCast_cpow_of_pos hn, neg_re, ofReal_re]
    simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one n) (Real.rpow_nonneg (by positivity) _)
  have hS := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  have hterm := hS.of_nonneg_of_le (fun n => norm_nonneg _) hb
  exact norm_tsum_le_tsum_norm hterm |>.trans (hterm.tsum_le_tsum hb hS)

/-- The bound from the Euler product transfers to all real exponents just above one. -/
public lemma norm_even_series_lower {q : ℕ} [NeZero q] [Fact (1 < q)]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1)
    {s : ℝ} (hs : 1 < s) :
    ((16 : ℝ) * q)⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q.pos_of_neZero
  let a : ℝ := 16 * q
  have ha : 16 ≤ a := by dsimp [a]; linarith
  have ha0 : 0 < a := by linarith
  let t : ℝ := a⁻¹ ^ 8
  have ht : 0 < t := by positivity
  have hta : t ≤ 1 / 2 := by
    dsimp [t]
    have hi : a⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha
    have hle : a⁻¹ ^ 7 ≤ 1 := pow_le_one₀ (by positivity) (hi.trans (by norm_num))
    rw [show (8 : ℕ) = 7 + 1 by decide, pow_succ']
    exact (mul_le_of_le_one_right (by positivity) hle).trans (hi.trans (by norm_num))
  let u := s + t
  have hu : 1 < u := by dsimp [u]; linarith
  have huv : 1 + (u - 1)⁻¹ ≤ 2 * t⁻¹ := by
    have h₁ := inv_anti₀ ht (show t ≤ u - 1 by dsimp [u]; linarith)
    have h₂ := one_le_inv₀ (show 0 < t from ht) |>.2 (by linarith)
    linarith
  have htriv := (norm_series_le_zeta_sum (1 : DirichletCharacter ℂ q) hu).trans
    ((zeta_sum_bounds hu).2.trans huv)
  have hquad := norm_char_series_le (χ ^ 2) hχ2 hu
  have hprod := χ.norm_LSeries_product_ge_one (x := u - 1) (by linarith) 0
  have he : (1 : ℂ) + (↑(u - 1) : ℂ) = u := by push_cast; ring
  simp only [ofReal_zero, mul_zero, add_zero, he, norm_mul, norm_pow] at hprod
  apply le_of_not_gt
  intro hlt
  change ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ < t at hlt
  have hdiff := norm_char_series_sub_le χ hχ hs (show s ≤ u by dsimp [u]; linarith)
  rw [show u - s = t by dsimp [u]; ring] at hdiff
  have hul : ‖LSeries (fun n : ℕ => χ n) (u : ℂ)‖ ≤ a * t := calc
    _ ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ +
          ‖LSeries (fun n : ℕ => χ n) (s : ℂ) - LSeries (fun n : ℕ => χ n) (u : ℂ)‖ :=
      norm_le_insert (LSeries (fun n : ℕ => χ n) (s : ℂ))
        (LSeries (fun n : ℕ => χ n) (u : ℂ))
    _ ≤ t + 2 * q * t := add_le_add hlt.le hdiff
    _ = (1 + 2 * (q : ℝ)) * t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) ht.le
  have hr : (2 * t⁻¹) ^ 3 * (a * t) ^ 4 * (q : ℝ) < 1 := by
    have hta₁ : t ≠ 0 := ht.ne'
    have hta₂ : t * a ^ 8 = 1 := by dsimp [t]; rw [← mul_pow, inv_mul_cancel₀ ha0.ne', one_pow]
    have hq' : (8 : ℝ) * q < a ^ 4 := by
      have ha₁ : 1 ≤ a := by linarith
      have hpow := (le_self_pow₀ ha₁ (by decide : 4 ≠ 0))
      dsimp [a] at hpow ⊢
      linarith
    have heq : (2 * t⁻¹) ^ 3 * (a * t) ^ 4 * (q : ℝ) = (8 * q) * (a ^ 4 * t) := by
      field_simp [ht.ne']
      ring
    rw [heq]
    calc
      _ < a ^ 4 * (a ^ 4 * t) := mul_lt_mul_of_pos_right hq' (by positivity)
      _ = t * a ^ 8 := by ring
      _ = 1 := hta₂
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) htriv 3
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hul 4
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  exact hr.not_ge (hprod.trans (mul_le_mul h₃ hquad (norm_nonneg _) (by positivity)))

/-- The prime terms of a character approximate the logarithm of its series norm. -/
public lemma prime_char_sum_approx {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℝ} (hs : 1 < s) :
    |(∑' p : Nat.Primes, (χ p.val).re * (p.val : ℝ) ^ (-s)) -
      Real.log ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖| ≤
        ∑' p : Nat.Primes, (p.val : ℝ) ^ (-2 : ℝ) := by
  let w (p : Nat.Primes) := (p.val : ℝ) ^ (-s)
  let z (p : Nat.Primes) := χ p.val * (p.val : ℂ) ^ (-(s : ℂ))
  let F (p : Nat.Primes) := -Complex.log (1 - z p)
  have hs' : 1 < (s : ℂ).re := by simpa
  have hnorm (p : Nat.Primes) : ‖z p‖ ≤ w p := by
    simp only [z, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re, ofReal_re, w]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hw (p : Nat.Primes) : w p ≤ (p.val : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_le) (by linarith)
  have hb (p : Nat.Primes) : ‖F p - z p‖ ≤ (p.val : ℝ) ^ (-2 : ℝ) := by
    have hhalf := (hnorm p).trans <| (hw p).trans <|
      inv_anti₀ (show (0 : ℝ) < 2 by norm_num) (by exact_mod_cast p.prop.two_le)
    have hh : ‖z p‖ < 1 := hhalf.trans_lt (by norm_num)
    have H := norm_log_one_sub_inv_sub_self_le hh
    have harg := slitPlane_arg_ne_pi (mem_slitPlane_of_norm_lt_one (z := -z p)
      (by simpa only [norm_neg] using hh))
    rw [Complex.log_inv (1 - z p) (by simpa only [sub_eq_add_neg] using harg)] at H
    refine H.trans ?_
    have h_inv : (1 - ‖z p‖)⁻¹ ≤ 2 :=
      (inv_le_comm₀ (by linarith : 0 < 1 - ‖z p‖) (by norm_num : (0 : ℝ) < 2)).mpr
        (by linarith)
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_two, ← inv_pow]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((hnorm p).trans (hw p)) 2
    calc
      ‖z p‖ ^ 2 * (1 - ‖z p‖)⁻¹ / 2 ≤ ((p.val : ℝ)⁻¹ ^ 2) * 2 / 2 := by gcongr
      _ = _ := by ring
  have hwS := Nat.Primes.summable_rpow.mpr (show -s < -1 by linarith)
  have hzS : Summable z := (hwS.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm).of_norm
  have hFS : Summable F := χ.summable_neg_log_one_sub_mul_prime_cpow hs'
  have hR : Real.log ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ = ∑' p : Nat.Primes, (F p).re := by
    rw [← χ.LSeries_eulerProduct_exp_log hs']
    change Real.log ‖Complex.exp (∑' p, F p)‖ = _
    rw [norm_exp, Real.log_exp, re_tsum hFS]
  have hre (p : Nat.Primes) : (z p).re = (χ p.val).re * w p := by
    have hcast : (p.val : ℂ) ^ (-(s : ℂ)) = (w p : ℂ) := by
      dsimp [w]
      rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
    change (χ (p.val : ZMod q) * (p.val : ℂ) ^ (-(s : ℂ))).re =
      (χ (p.val : ZMod q)).re * w p
    rw [hcast]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hZ : (∑' p : Nat.Primes, (χ p.val).re * (p.val : ℝ) ^ (-s)) =
      ∑' p : Nat.Primes, (z p).re :=
    tsum_congr fun p => (hre p).symm
  rw [hZ, hR]
  have hsum := (Nat.Primes.summable_rpow.mpr (show (-2 : ℝ) < -1 by norm_num))
  have hpoint (p : Nat.Primes) : ‖(z p).re - (F p).re‖ ≤ (p.val : ℝ) ^ (-2 : ℝ) := by
    rw [Real.norm_eq_abs, abs_sub_comm, ← sub_re]
    exact (abs_re_le_norm _).trans (hb p)
  have hsumm := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  rw [← (hasSum_re hzS.hasSum).summable.tsum_sub (hasSum_re hFS.hasSum).summable,
    ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum hpoint hsum)

/-- At prime-power level the principal character retains at least half the zeta pole. -/
public lemma norm_one_series_lower {q r : ℕ} [NeZero q] (hfac : q.primeFactors = {r})
    (hr : r.Prime) {s : ℝ} (hs : 1 < s) :
    (s - 1)⁻¹ / 2 ≤ ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ q) n) (s : ℂ)‖ := by
  have hs' : 1 < (s : ℂ).re := by simpa
  have h := DirichletCharacter.LSeries_changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1) hs'
  rw [DirichletCharacter.changeLevel_one, hfac, prod_singleton] at h
  have hz : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) (s : ℂ) =
      ((∑' n : ℕ, (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [show (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) = (1 : ℕ → ℂ) from
      funext fun n => MulChar.one_apply (isUnit_of_subsingleton _), LSeries_one_eq_riemannZeta hs',
      zeta_eq_tsum_one_div_nat_cpow hs', Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [one_div, ← cpow_neg, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [h, hz, MulChar.one_apply (isUnit_of_subsingleton _), one_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]
  have hfac' : (1 / 2 : ℝ) ≤ ‖1 - (r : ℂ) ^ (-(s : ℂ))‖ := by
    have H : ‖(r : ℂ) ^ (-(s : ℂ))‖ ≤ (2 : ℝ)⁻¹ := by
      rw [norm_natCast_cpow_of_pos hr.pos, neg_re, ofReal_re]
      have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_le
      calc
        _ ≤ (r : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
        _ ≤ _ := by
          rw [Real.rpow_neg_one]
          exact inv_anti₀ (by norm_num) (by exact_mod_cast hr.two_le)
    have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) ^ (-(s : ℂ)))
    simp only [norm_one] at h
    linarith
  rw [div_eq_mul_one_div]
  exact mul_le_mul (zeta_sum_bounds hs).1 hfac' (by norm_num)
    (tsum_nonneg fun _ => by positivity)

/-- The sum of reciprocal prime squares bounding the error in the logarithmic Euler product. -/
@[expose] public noncomputable def eulerError : ℝ := ∑' p : Nat.Primes, (p.val : ℝ) ^ (-2 : ℝ)

private abbrev sievePrimes (p : ℕ) (x y : ℝ) : Finset ℕ :=
  (⌊x⌋₊.primesLE).filter fun r : ℕ => (r : ZMod p) = -1 ∧ y < (r : ℝ)

private abbrev primeMass (q : ℕ) (s : ℝ) :=
  ∑' r : Nat.Primes, if (r.val : ZMod q) = -1 then (r.val : ℝ) ^ (-s) else 0

private abbrev charMass {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) :=
  ∑' r : Nat.Primes, (χ r.val).re * (r.val : ℝ) ^ (-s)

-- Group the prime contributions by characters before comparing two exponents.
private lemma sum_charMass {q : ℕ} [NeZero q] {s : ℝ} (hs : 1 < s) :
    ∑ χ : DirichletCharacter ℂ q, (χ (-1)).re * charMass χ s = q.totient * primeMass q s := by
  classical
  let w (r : Nat.Primes) := (r.val : ℝ) ^ (-s)
  let F (χ : DirichletCharacter ℂ q) (r : Nat.Primes) := (χ r.val).re * w r
  let a (χ : DirichletCharacter ℂ q) := (χ (-1)).re
  have hF (χ : DirichletCharacter ℂ q) : Summable (F χ) := by
    apply Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr (by linarith : -s < -1))
    intro r
    change ‖(χ (r.val : ZMod q)).re * w r‖ ≤ w r
    rw [norm_mul, Real.norm_of_nonneg (by dsimp [w]; positivity : 0 ≤ w r), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by dsimp [w]; positivity)
      ((abs_re_le_norm _).trans (χ.norm_le_one _))
  have hunit : IsUnit (-1 : ZMod q) := by simp
  have horth (p : Nat.Primes) :
      ∑ χ : DirichletCharacter ℂ q, a χ * F χ p =
        (q.totient : ℝ) * (if (p.val : ZMod q) = -1 then w p else 0) := by
    have H := congrArg Complex.re (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit
      (p.val : ZMod q))
    change (∑ χ : DirichletCharacter ℂ q, χ (-1 : ZMod q)⁻¹ * χ (p.val : ZMod q)).re =
      (if (-1 : ZMod q) = (p.val : ZMod q) then (q.totient : ℂ) else 0).re at H
    have hinv : (-1 : ZMod q)⁻¹ = -1 := by simp
    simp only [hinv, Complex.re_sum, mul_re] at H
    have him (χ : DirichletCharacter ℂ q) : (χ (-1)).im = 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he, one_im]
      · rw [ho, neg_im, one_im, neg_zero]
    simp only [him, zero_mul, sub_zero] at H
    rw [show (∑ χ : DirichletCharacter ℂ q, a χ * F χ p) =
      (∑ χ : DirichletCharacter ℂ q, (χ (-1)).re * (χ p.val).re) * w p by
        rw [sum_mul]; simp only [a, F, mul_assoc], H]
    by_cases h : (p.val : ZMod q) = -1 <;> simp [h, eq_comm (a := (-1 : ZMod q))]
  change (∑ χ, a χ * ∑' r, F χ r) = _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun χ _ => (hF χ).mul_left (a χ))]
  simp_rw [horth, tsum_mul_left]
  rfl

private lemma norm_series_lower {p : ℕ} [NeZero p] [Fact (1 < p)] (χ : DirichletCharacter ℂ p)
    (hc : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    Real.exp (-200 * p) ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.pos_of_neZero
  by_cases h : χ ^ 2 = 1
  · refine le_trans ?_ (MetaMathlibExt.card_not_dvd_sigma_le.quadratic_lower hc h hs)
    change Real.exp _ ≤ ((4 : ℝ) ^ (8 * p + 8))⁻¹
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_inv, Real.log_pow]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (show 0 ≤ 8 * (p : ℝ) + 8 by positivity), hp]
  · refine le_trans ?_ (norm_even_series_lower χ hc h hs)
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow, Real.log_inv]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < (16 : ℝ) * p by positivity)]

private lemma charMass_diff {p : ℕ} [NeZero p] [Fact (1 < p)] (χ : DirichletCharacter ℂ p)
    (hc : χ ≠ 1) {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u)
    (hu : u - 1 ≤ Real.exp (-205 * p)) :
    |charMass χ s - charMass χ u| ≤ 2 * eulerError + 1 := by
  let L (t : ℝ) := LSeries (fun n : ℕ => χ n) (t : ℂ)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast p.pos_of_neZero
  have hshift : ‖L s - L u‖ ≤ Real.exp (-200 * p) := calc
    _ ≤ 2 * p * (u - s) := norm_char_series_sub_le χ hc hs hsu
    _ ≤ Real.exp (5 * p) * Real.exp (-205 * p) := by
      apply mul_le_mul _ (by linarith) (by linarith) (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (5 * p)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hn {v : ℝ} (hv : 1 < v) : 0 < ‖L v‖ := (Real.exp_pos _).trans_le (norm_series_lower χ hc hv)
  have hdiff := norm_sub_norm_le (L s) (L u)
  have hdiff' := norm_sub_norm_le (L u) (L s)
  rw [norm_sub_rev] at hdiff'
  have hr (v w : ℝ) (hv : 1 < v) (hw : 1 < w) (hd : ‖L v‖ - ‖L w‖ ≤ ‖L s - L u‖) :
      Real.log ‖L v‖ ≤ 1 + Real.log ‖L w‖ := by
    have hb : ‖L v‖ ≤ 2 * ‖L w‖ := by linarith only [hd, hshift, norm_series_lower χ hc hw]
    have hh := Real.log_le_log (hn hv) hb
    rw [Real.log_mul (by norm_num) (hn hw).ne'] at hh
    linarith only [hh, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha : |charMass χ s - Real.log ‖L s‖| ≤ eulerError := prime_char_sum_approx χ hs
  have hb : |charMass χ u - Real.log ‖L u‖| ≤ eulerError :=
    prime_char_sum_approx χ (hs.trans_le hsu)
  have hv := hs.trans_le hsu
  have h₁ := hr s u hs hv hdiff
  have h₂ := hr u s hv hs hdiff'
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, h₁, h₂]

-- Subtracting the two character expansions cancels the nonprincipal contributions up to O(1).
private lemma primeMass_diff {p r : ℕ} [NeZero p] [Fact (1 < p)]
    (hfac : p.primeFactors = {r}) (hr : r.Prime)
    {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u) (hu1 : u - 1 ≤ 1)
    (hu : u - 1 ≤ Real.exp (-205 * p)) :
    (Real.log (u - 1) - Real.log (s - 1)) / (p.totient : ℝ) - (2 * eulerError + 4) ≤
      primeMass p s - primeMass p u := by
  classical
  let E := 2 * eulerError + 4
  let d := Real.log (u - 1) - Real.log (s - 1)
  have hunit : IsUnit (-1 : ZMod p) := by simp
  have h0 : 0 < s - 1 := by linarith
  have h1 : 0 < u - 1 := by linarith
  have hφ : 0 < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr p.pos_of_neZero)
  have ht (χ : DirichletCharacter ℂ p) :
      (if χ = 1 then d else 0) - E ≤ (χ (-1)).re * (charMass χ s - charMass χ u) := by
    rcases eq_or_ne χ 1 with rfl | hne
    · simp only [ite_true, MulChar.one_apply hunit, one_re, one_mul]
      let L (t : ℝ) := LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ p) n) (t : ℂ)
      have hlo : (s - 1)⁻¹ / 2 ≤ ‖L s‖ := norm_one_series_lower hfac hr hs
      have hhi : ‖L u‖ ≤ 2 / (u - 1) := calc
        _ ≤ _ := (norm_series_le_zeta_sum _ (hs.trans_le hsu)).trans
          (zeta_sum_bounds (hs.trans_le hsu)).2
        _ ≤ _ := by rw [le_div_iff₀ h1, add_mul, inv_mul_cancel₀ h1.ne']; linarith
      have hLs := Real.log_le_log (by positivity) hlo
      have hpLu : 0 < ‖L u‖ := norm_pos_iff.mpr (DirichletCharacter.LSeries_ne_zero_of_one_lt_re _
        (by simpa only [ofReal_re] using hs.trans_le hsu))
      have hLu := Real.log_le_log hpLu hhi
      rw [Real.log_div (inv_ne_zero h0.ne') (by norm_num), Real.log_inv] at hLs
      rw [Real.log_div (by norm_num) h1.ne'] at hLu
      have ha : |charMass (1 : DirichletCharacter ℂ p) s - Real.log ‖L s‖| ≤ eulerError :=
        prime_char_sum_approx (1 : DirichletCharacter ℂ p) hs
      have hb : |charMass (1 : DirichletCharacter ℂ p) u - Real.log ‖L u‖| ≤ eulerError :=
        prime_char_sum_approx (1 : DirichletCharacter ℂ p) (hs.trans_le hsu)
      dsimp only [E,d]
      linarith only [(abs_le.mp ha).1, (abs_le.mp hb).2, hLs, hLu,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [ite_eq_right hne, zero_sub]
      have hbound := charMass_diff χ hne hs hsu hu
      rcases χ.even_or_odd with he | ho
      · rw [he, one_re, one_mul]; dsimp [E]; linarith [(abs_le.mp hbound).1]
      · rw [ho, neg_re, one_re, neg_one_mul]; dsimp [E]; linarith [(abs_le.mp hbound).2]
  have hsum := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ p))) fun χ _ => ht χ
  have hcard : Fintype.card (DirichletCharacter ℂ p) = p.totient :=
    Nat.card_eq_fintype_card.symm.trans
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p)
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, hcard,
    nsmul_eq_mul, mul_sub, sum_charMass hs, sum_charMass (hs.trans_le hsu)] at hsum
  apply le_of_mul_le_mul_right (a := (p.totient : ℝ)) _ hφ
  rw [sub_mul, div_mul_cancel₀ _ hφ.ne']
  dsimp only [E, d] at hsum
  linarith only [hsum]

-- Compare an interval of primes with the difference of two absolutely convergent sums.
private lemma truncated_mass {p : ℕ} {x y a b : ℝ} (hx : 1 < x) (hy : 1 ≤ y)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hax : Real.exp (1 / a) = x)
    (hby : b * Real.log y ≤ 1) :
    primeMass p (1 + a) - primeMass p (1 + b) ≤
      (∑ r ∈ sievePrimes p x y, (r : ℝ)⁻¹) + 9 := by
  classical
  let A : Set ℕ := {n | n.Prime ∧ (n : ZMod p) = -1}
  let W (t : ℝ) := A.indicator fun n : ℕ => (n : ℝ) ^ (-(1 + t))
  have hw {t : ℝ} (ht : 0 < t) : Summable (W t) :=
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + t) < -1)).indicator _
  have hm (t : ℝ) : primeMass p (1 + t) = ∑' n, W t n := by
    let G (n : ℕ) := if (n : ZMod p) = -1 then (n : ℝ) ^ (-(1 + t)) else 0
    calc
      _ = ∑' n : ℕ, {n | n.Prime}.indicator G n := _root_.tsum_subtype {n : ℕ | n.Prime} G
      _ = _ := by
        apply tsum_congr
        intro n
        by_cases h : n.Prime <;> simp [W, A, G, Set.indicator, h]
  let S := ⌊y⌋₊.primesLE
  let M := sievePrimes p x y
  let T : Set ℕ := {r | r.Prime ∧ x < (r : ℝ)}
  let U := (S : Set ℕ).indicator fun n => b * (Real.log n / n)
  let V := (M : Set ℕ).indicator fun n => (n : ℝ)⁻¹
  let Z := T.indicator fun n => (n : ℝ) ^ (-(1 + a))
  have hU : Summable U := summable_of_ne_finset_zero (s := S)
    fun n hn => Set.indicator_of_notMem hn _
  have hV : Summable V := summable_of_ne_finset_zero (s := M)
    fun n hn => Set.indicator_of_notMem hn _
  have hZ : Summable Z := (Real.summable_nat_rpow.mpr (by linarith : -(1 + a) < -1)).indicator _
  have hu0 (n) : 0 ≤ U n := Set.indicator_nonneg (fun n _ => mul_nonneg hb.le
    (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _))) n
  have hv0 (n) : 0 ≤ V n := Set.indicator_nonneg (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg _)) n
  have hz0 (n) : 0 ≤ Z n :=
    Set.indicator_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) n
  have hpoint (n : ℕ) : W a n - W b n ≤ (U + V + Z) n := by
    change _ ≤ U n + V n + Z n
    by_cases hn : n ∈ A
    · change n.Prime ∧ (n : ZMod p) = -1 at hn
      rw [show W a n = _ from Set.indicator_of_mem (s := A) hn _,
        show W b n = _ from Set.indicator_of_mem (s := A) hn _]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn.1.pos
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.one_le
      have hna : (n : ℝ) ^ (-(1 + a)) ≤ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hnr (by linarith)
      have hnb : 0 ≤ (n : ℝ) ^ (-(1 + b)) := by positivity
      by_cases hnx : x < (n : ℝ)
      · have ht : n ∈ T := ⟨hn.1, hnx⟩
        rw [show Z n = _ from Set.indicator_of_mem ht _]
        linarith only [hu0 n, hv0 n, hnb]
      by_cases hny : y < (n : ℝ)
      · have hnm : n ∈ M := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨(Nat.le_floor_iff (by linarith)).mpr (le_of_not_gt hnx), hn.1⟩, hn.2, hny⟩
        rw [show V n = _ from Set.indicator_of_mem (s := (M : Set ℕ)) hnm _]
        linarith only [hu0 n, hz0 n, hna, hnb]
      have hns : n ∈ S := Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr
        (le_of_not_gt hny), hn.1⟩
      rw [show U n = _ from Set.indicator_of_mem (s := (S : Set ℕ)) hns _]
      have hpow : (n : ℝ) ^ (-(1 + b)) = (n : ℝ)⁻¹ * Real.exp (-(b * Real.log n)) := by
        rw [neg_add, Real.rpow_add hn', Real.rpow_neg_one, Real.rpow_def_of_pos hn']
        congr 2; ring
      rw [hpow, div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(b * Real.log n)))
        (inv_nonneg.mpr hn'.le)
      linarith only [hh, hna, hz0 n, hv0 n]
    · simp only [W, Set.indicator_of_notMem hn, sub_self]
      linarith only [hu0 n, hv0 n, hz0 n]
  have hhead : ∑' n, U n ≤ 8 := calc
    _ = ∑ n ∈ S, b * (Real.log n / n) := by
      rw [tsum_eq_sum (s := S) (fun n hn => Set.indicator_of_notMem hn _ : ∀ n ∉ S, U n = 0)]
      exact sum_congr rfl fun n hn => Set.indicator_of_mem (s := (S : Set ℕ)) hn _
    _ ≤ b * (8 * Real.log (⌊y⌋₊ : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Nat.sum_primesLE_log_div_le _) hb.le
    _ ≤ 8 := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hy))
        (Nat.floor_le (by linarith))
      linarith only [mul_le_mul_of_nonneg_left hlog hb.le, hby]
  have hmid : ∑' n, V n = ∑ n ∈ M, (n : ℝ)⁻¹ := by
    rw [tsum_eq_sum (s := M) (fun n hn => Set.indicator_of_notMem hn _ : ∀ n ∉ M, V n = 0)]
    exact sum_congr rfl fun n hn => Set.indicator_of_mem (s := (M : Set ℕ)) hn _
  have htail : ∑' n, Z n ≤ 0.9235 := by
    have h := MetaMathlibExt.tsum_rpow_neg_primes_gt_exp_inv_le ha ha1
    rw [hax] at h
    exact (_root_.tsum_subtype T (fun n => (n : ℝ) ^ (-(1 + a)))).ge.trans h
  rw [hm, hm, ← (hw ha).tsum_sub (hw hb)]
  have h := ((hw ha).sub (hw hb)).tsum_le_tsum hpoint ((hU.add hV).add hZ)
  simp only [Pi.add_apply] at h
  rw [(hU.add hV).tsum_add hZ, hU.tsum_add hV, hmid] at h
  linarith only [h, hhead, htail]

-- The fixed-modulus bound used for the totient estimates follows from the same comparison.
private lemma progression_reciprocal_sum_lower {q r : ℕ} [NeZero q] [Fact (1 < q)]
    (hfac : q.primeFactors = {r}) (hr : r.Prime) (hφ : 2 ≤ q.totient)
    {x : ℝ} (hx : Real.exp 4 ≤ x) :
    Real.log (Real.log x) / (2 * q) - (135 + eulerError) * q ≤
      ∑ p ∈ (⌊x⌋₊.primesLE).filter (fun p : ℕ => (p : ZMod q) = -1), (p : ℝ)⁻¹ := by
  let a := (Real.log x)⁻¹
  let b := Real.exp (-205 * q)
  have hx0 := (Real.exp_pos _).trans_le hx
  have hx1 := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hx
  have hl := (Real.le_log_iff_exp_le hx0).mpr hx
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hb : 0 < b := Real.exp_pos _
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : 1 < q)
  have hφ2 : (2 : ℝ) ≤ q.totient := by exact_mod_cast hφ
  have hφ0 : 0 < (q.totient : ℝ) := by linarith
  have hE : 0 ≤ eulerError := tsum_nonneg fun _ => by positivity
  have he : sievePrimes q x 1 = (⌊x⌋₊.primesLE).filter (fun p : ℕ => (p : ZMod q) = -1) := by
    ext p
    simp only [sievePrimes, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by
      exact_mod_cast (Nat.mem_primesLE.mp h.1).2.one_lt⟩⟩
  rw [← he]
  have hnn : 0 ≤ ∑ p ∈ sievePrimes q x 1, (p : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have hweak : (Real.log b - Real.log a) / (q.totient : ℝ) ≤
      (∑ p ∈ sievePrimes q x 1, (p : ℝ)⁻¹) + 2 * eulerError + 13 := by
    by_cases hab : a ≤ b
    · have hdiff := primeMass_diff hfac hr (s := 1 + a) (u := 1 + b) (by linarith)
        (by linarith) (by linarith) (by simp only [add_sub_cancel_left, b, le_refl])
      have htr := truncated_mass (p := q) hx1 (le_refl (1 : ℝ)) ha
        (inv_le_one_of_one_le₀ (by linarith)) hb (by simp [a, Real.exp_log hx0]) (by simp)
      simp only [add_sub_cancel_left] at hdiff
      linarith only [hdiff, htr]
    · have hh := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hb
        (le_of_not_ge hab))) hφ0.le
      linarith only [hh, hnn, hE]
  simp only [b, a, Real.log_exp, Real.log_inv, sub_neg_eq_add] at hweak
  have hcost : (205 * q : ℝ) / (q.totient : ℝ) ≤ 103 * q := by
    apply (div_le_iff₀ hφ0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hφ2 (show 0 ≤ 103 * (q : ℝ) by positivity), hq]
  have hden : (q.totient : ℝ) ≤ 2 * q := by
    have hh : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    linarith
  have hcmp := div_le_div_of_nonneg_left (Real.log_nonneg (show 1 ≤ Real.log x by linarith))
    hφ0 hden
  rw [add_div, neg_mul, neg_div] at hweak
  linarith only [hweak, hcmp, hcost, mul_le_mul_of_nonneg_right hq hE, hq]

private abbrev smallPrimes (y : ℝ) : Finset ℕ :=
  (⌊y⌋₊.primesLE).filter fun p : ℕ => (p : ZMod 4) = -1

private lemma mem_smallPrimes {y : ℝ} {p : ℕ} (hp : p ∈ smallPrimes y) :
    p ≤ ⌊y⌋₊ ∧ p.Prime ∧ p % 4 = 3 := by
  obtain ⟨hp₀, hp₁⟩ := mem_filter.mp hp
  have he : (3 : ZMod 4) = -1 := by decide
  rw [← he] at hp₁
  exact ⟨(Nat.mem_primesLE.mp hp₀).1, (Nat.mem_primesLE.mp hp₀).2,
    ZMod.natCast_eq_natCast_iff' p 3 4 |>.mp hp₁⟩

private lemma sieve_reciprocals_lower {p : ℕ} {x y : ℝ}
    (hx : Real.exp 4 ≤ x) (hy : 1 ≤ y) (hyx : y ^ 4 = Real.log (Real.log x))
    (hylarge : 2 * (137 + eulerError) ≤ y) (hp : p ∈ smallPrimes y) :
    y ^ 2 ≤ ∑ r ∈ sievePrimes p x y, (r : ℝ)⁻¹ := by
  obtain ⟨hpy, hp, hp4⟩ := mem_smallPrimes hp
  let nonzero_p : NeZero p := ⟨hp.ne_zero⟩
  let p_gt_one : Fact (1 < p) := ⟨hp.one_lt⟩
  have H := progression_reciprocal_sum_lower hp.primeFactors hp
    (by rw [Nat.totient_prime hp]; omega) hx
  let A := (⌊x⌋₊.primesLE).filter fun r : ℕ => (r : ZMod p) = -1
  have heq : sievePrimes p x y = A.filter (fun r : ℕ => y < (r : ℝ)) := by
    rw [filter_filter]
  have hdec := sum_filter_add_sum_filter_not A (fun r : ℕ => y < (r : ℝ))
    (fun r => (r : ℝ)⁻¹)
  have hsmall : ∑ r ∈ A.filter (fun r : ℕ => ¬ y < (r : ℝ)), (r : ℝ)⁻¹ ≤ y := by
    calc
      _ ≤ ∑ _r ∈ A.filter (fun r : ℕ => ¬ y < (r : ℝ)), (1 : ℝ) := by
        apply sum_le_sum
        intro r hr
        exact inv_le_one_of_one_le₀ (by exact_mod_cast
          (Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hr).1).1).one_le)
      _ ≤ ∑ _r ∈ Icc 1 ⌊y⌋₊, (1 : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
          (s := A.filter (fun r : ℕ => ¬ y < (r : ℝ)))
          (t := Icc 1 ⌊y⌋₊)
        · intro r hr
          have hrp := Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hr).1).1
          exact mem_Icc.mpr ⟨hrp.one_le, (Nat.le_floor_iff (by linarith)).mpr
            (le_of_not_gt (mem_filter.mp hr).2)⟩
        · intro r _ _
          positivity
      _ ≤ _ := by simpa [Nat.card_Icc] using Nat.floor_le (show 0 ≤ y by linarith)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpy' : (p : ℝ) ≤ y := ((Nat.cast_le (α := ℝ)).mpr hpy).trans (Nat.floor_le (by linarith))
  have hE : 0 ≤ eulerError := tsum_nonneg fun _ => by positivity
  have hb : 0 ≤ 135 + eulerError := by linarith
  have hmain : y ^ 3 / 2 ≤ Real.log (Real.log x) / (2 * p) := by
    rw [← hyx]
    calc
      _ = y ^ 4 / (2 * y) := by field_simp [show y ≠ 0 by linarith]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith)
  have hC := mul_le_mul_of_nonneg_left hpy' hb
  have hly : 0 ≤ y := by linarith
  have hy₁ : y ≤ y ^ 2 := by nlinarith only [mul_nonneg hly (sub_nonneg.mpr hy)]
  have hstep := mul_le_mul_of_nonneg_right hylarge (sq_nonneg y)
  have hstep' := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ 136 + eulerError by linarith)
  rw [heq]
  change _ ≤ ∑ r ∈ A, (r : ℝ)⁻¹ at H
  linarith only [H, hdec, hsmall, hmain, hC, hstep, hstep']

private lemma square_reciprocals_le {m N : ℕ} (hm : 0 < m) :
    ∑ r ∈ Ioc m N, ((r : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ := by
  let g (t : ℝ) := t ^ (-2 : ℝ)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha : AntitoneOn g (Set.Icc (m : ℝ) (N : ℝ)) := by
    intro u hu v _ huv
    exact Real.rpow_le_rpow_of_nonpos (hm0.trans_le hu.1) huv (by norm_num)
  have hI : IntegrableOn g (Set.Ioi (m : ℝ)) := integrableOn_Ioi_rpow_of_lt (by norm_num) hm0
  have h := AntitoneOn.sum_Ico_le_integral ha hI
    (fun _ ht => Real.rpow_nonneg (hm0.trans ht).le _)
  have he : (∑ r ∈ Ioc m N, ((r : ℝ) ^ 2)⁻¹) =
      ∑ n ∈ Ico m N, g ((n + 1 : ℕ) : ℝ) := by
    symm
    refine sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n _ k _ hnk
      omega
    · intro r hr
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hr
      exact ⟨r - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n _
      change ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_two]
  rw [he]
  refine h.trans_eq ?_
  simp only [g, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hm0]
  norm_num [Real.rpow_neg_one]

private lemma dvd_sigma_of_prime_factor {p r n : ℕ} (hr : r.Prime)
    (hmod : (r : ZMod p) = -1) (hdiv : r ∣ n) (hsq : ¬ r ^ 2 ∣ n) :
    p ∣ ArithmeticFunction.sigma 1 n := by
  obtain ⟨m, rfl⟩ := hdiv
  have hcop : r.Coprime m := hr.coprime_iff_not_dvd.mpr fun hm =>
    hsq (by simpa [pow_two] using Nat.mul_dvd_mul_left r hm)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    show ArithmeticFunction.sigma 1 r = r + 1 by
      simpa [sum_range_succ, add_comm] using
        ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hr]
  apply dvd_mul_of_dvd_left
  apply (ZMod.natCast_eq_zero_iff (r + 1) p).mp
  push_cast
  rw [hmod, neg_add_cancel]

private abbrev squareDivisors (x y : ℝ) :=
  (Ioc ⌊y⌋₊ ⌊x⌋₊).biUnion fun r => (Icc 1 ⌊x⌋₊).filter fun n => r ^ 2 ∣ n

private abbrev siftedForSigma (p : ℕ) (x y : ℝ) :=
  (Icc 1 ⌊x⌋₊).filter fun n => ∀ r ∈ sievePrimes p x y, ¬ r ∣ n

-- A sieving prime either does not divide an exception or divides it at least twice.
private lemma exceptional_subset (p : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (Icc 1 ⌊x⌋₊).filter (fun n => ¬ p ∣ ArithmeticFunction.sigma 1 n) ⊆
      siftedForSigma p x y ∪ squareDivisors x y := by
  classical
  let P := sievePrimes p x y
  intro n hn
  obtain ⟨hnI, hnσ⟩ := mem_filter.mp hn
  by_cases hu : ∀ r ∈ P, ¬ r ∣ n
  · exact mem_union_left _ (mem_filter.mpr ⟨hnI, hu⟩)
  push Not at hu
  obtain ⟨r, hr, hrd⟩ := hu
  obtain ⟨hrI, hmod, hry⟩ := mem_filter.mp hr
  obtain ⟨hrx, hprime⟩ := Nat.mem_primesLE.mp hrI
  have hsq : r ^ 2 ∣ n := by
    by_contra h
    exact hnσ (dvd_sigma_of_prime_factor hprime hmod hrd h)
  have hfloor : ⌊y⌋₊ < r := by
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ y)).trans_lt hry
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨r, mem_Ioc.mpr ⟨hfloor, hrx⟩, mem_filter.mpr ⟨hnI, hsq⟩⟩)

open Classical in
private lemma siftedForSigma_le {C : ℝ} (hsieve : ∀ P : Set ℕ, (∀ r ∈ P, r.Prime) →
    ∀ x : ℝ, 1 < x →
      (((Icc 1 ⌊x⌋₊).filter fun n => ∀ r ∈ P, ¬ r ∣ n).card : ℝ) ≤
        C * x * Real.exp (-∑ r ∈ (Iic ⌊x⌋₊).filter (· ∈ P), (1 : ℝ) / r))
    (p : ℕ) {x : ℝ} (hx : 1 < x) (y : ℝ) :
    ((siftedForSigma p x y).card : ℝ) ≤ C * x * Real.exp (-∑ r ∈ sievePrimes p x y, (r : ℝ)⁻¹) := by
  classical
  let P := sievePrimes p x y
  have hU := hsieve (↑P) (fun r hr => (Nat.mem_primesLE.mp (mem_filter.mp hr).1).2) x hx
  have he (inst : DecidablePred fun r => r ∈ (↑P : Set ℕ)) :
      @Finset.filter ℕ (· ∈ (↑P : Set ℕ)) inst (Iic ⌊x⌋₊) = P := by
    ext r
    simp only [mem_filter, mem_Iic, mem_coe]
    exact and_iff_right_of_imp fun hr => (Nat.mem_primesLE.mp (mem_filter.mp hr).1).1
  have hfilter (inst : DecidablePred fun n : ℕ => ∀ r ∈ (↑P : Set ℕ), ¬ r ∣ n) :
      @Finset.filter ℕ (fun n => ∀ r ∈ (↑P : Set ℕ), ¬ r ∣ n) inst (Icc 1 ⌊x⌋₊) =
        siftedForSigma p x y := by
    ext n
    simp only [siftedForSigma, P, mem_filter, mem_coe]
  rw [he, hfilter] at hU
  simpa only [one_div] using hU

private lemma squareDivisors_card_le {x y : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y) :
    ((squareDivisors x y).card : ℝ) ≤ 2 * x / y := by
  let I := Icc 1 ⌊x⌋₊
  let F r := I.filter fun n => r ^ 2 ∣ n
  have hF (r : ℕ) : ((F r).card : ℝ) ≤ x * ((r : ℝ) ^ 2)⁻¹ := by
    have heI : I = Ioc 0 ⌊x⌋₊ := by ext; simp [I]; omega
    simp only [F, heI, Nat.Ioc_filter_dvd_card_eq_div]
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
  have hm : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hmf : 0 < (⌊y⌋₊ : ℝ) := Nat.cast_pos.mpr hm
  have hyf : y ≤ 2 * (⌊y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one y]
  change (((Ioc ⌊y⌋₊ ⌊x⌋₊).biUnion F).card : ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, ((F r).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ r ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, x * ((r : ℝ) ^ 2)⁻¹ := sum_le_sum fun r _ => hF r
    _ ≤ x * (⌊y⌋₊ : ℝ)⁻¹ := by rw [← mul_sum]; gcongr; exact square_reciprocals_le hm
    _ ≤ 2 * x / y := by
      rw [le_div_iff₀ (by linarith), mul_assoc]
      have hi := (div_le_iff₀ hmf).mpr (show y ≤ 2 * (⌊y⌋₊ : ℝ) from hyf)
      rw [div_eq_inv_mul] at hi
      nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ x by linarith)]

open Classical in
private lemma single_prime_sieve {C : ℝ} (hsieve : ∀ P : Set ℕ, (∀ r ∈ P, r.Prime) →
    ∀ x : ℝ, 1 < x →
      (((Icc 1 ⌊x⌋₊).filter fun n => ∀ r ∈ P, ¬ r ∣ n).card : ℝ) ≤
        C * x * Real.exp (-∑ r ∈ (Iic ⌊x⌋₊).filter (· ∈ P), (1 : ℝ) / r))
    (p : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 2 ≤ y) :
    (((Icc 1 ⌊x⌋₊).filter fun n => ¬ p ∣ ArithmeticFunction.sigma 1 n).card : ℝ) ≤
      C * x * Real.exp (-∑ r ∈ sievePrimes p x y, (r : ℝ)⁻¹) + 2 * x / y := by
  have h := (card_le_card (exceptional_subset p x (by linarith : 0 ≤ y))).trans (card_union_le _ _)
  exact (Nat.cast_le (α := ℝ)).mpr h |>.trans (by
    rw [Nat.cast_add]
    exact add_le_add (siftedForSigma_le hsieve p hx y) (squareDivisors_card_le (by linarith) hy))

open Classical in
private noncomputable def exceptions (x y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => ∃ p ∈ smallPrimes y, ¬ p ∣ ArithmeticFunction.sigma 1 n

open Classical in
/-- An exception avoids every prime in some sieve set or is divisible by a large square. -/
private lemma card_exceptions_le {C : ℝ}
    (hC : 0 < C)
    (hsieve : ∀ P : Set ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ x : ℝ, 1 < x →
      ((((Icc 1 ⌊x⌋₊).filter fun n => ∀ p ∈ P, ¬ p ∣ n).card : ℕ) : ℝ) ≤
        C * x * Real.exp (-∑ p ∈ (Iic ⌊x⌋₊).filter (· ∈ P), (1 : ℝ) / p))
    {x y : ℝ} (hx : Real.exp 4 ≤ x) (hy : 2 ≤ y) (hyx : y ^ 4 = Real.log (Real.log x))
    (hylarge : 2 * (137 + eulerError) ≤ y) :
    ((exceptions x y).card : ℝ) ≤ (C + 2) * x / y := by
  classical
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hx
  let U p := siftedForSigma p x y
  let D := squareDivisors x y
  have hsub : exceptions x y ⊆ (smallPrimes y).biUnion U ∪ D := by
    intro n hn
    obtain ⟨hnI, p, hp, hnp⟩ := mem_filter.mp hn
    rcases mem_union.mp (exceptional_subset p x (by linarith : 0 ≤ y)
      (mem_filter.mpr ⟨hnI, hnp⟩)) with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, hp, h⟩)
    · exact mem_union_right _ h
  have hU (p : ℕ) (hp : p ∈ smallPrimes y) :
      ((U p).card : ℝ) ≤ C * x * Real.exp (-y ^ 2) := by
    have h := siftedForSigma_le hsieve p hx1 y
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (sieve_reciprocals_lower hx (by linarith) hyx hylarge hp))) (by positivity))
  have hcard : ((smallPrimes y).card : ℝ) ≤ y := by
    have hh : smallPrimes y ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      obtain ⟨h₁, h₂, _⟩ := mem_smallPrimes hp
      exact mem_Icc.mpr ⟨h₂.one_le, h₁⟩
    have hb : ((smallPrimes y).card : ℝ) ≤ ((Icc 1 ⌊y⌋₊).card : ℝ) := by
      exact_mod_cast card_le_card hh
    exact hb.trans (by simpa [Nat.card_Icc] using Nat.floor_le (show 0 ≤ y by linarith))
  have hcardU : (((smallPrimes y).biUnion U).card : ℝ) ≤ C * x / y := by
    have hsum : (((smallPrimes y).biUnion U).card : ℝ) ≤
        ∑ p ∈ smallPrimes y, ((U p).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine hsum.trans ((sum_le_sum hU).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have hpos : 0 < y := by linarith
    have he : Real.exp (-y ^ 2) ≤ (y ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (sq_pos_of_pos hpos) (by linarith [Real.add_one_le_exp (y ^ 2)])
    calc
      _ ≤ y * (C * x * Real.exp (-y ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ y * (C * x * (y ^ 2)⁻¹) := by gcongr
      _ = _ := by field_simp [hpos.ne']
  have hcardD := squareDivisors_card_le (x := x) (by linarith) hy
  have hle : ((exceptions x y).card : ℝ) ≤
      (((smallPrimes y).biUnion U).card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith only [hle, hcardU, hcardD,
    show (C + 2) * x / y = C * x / y + 2 * x / y by ring]

private abbrev logFour (x : ℝ) : ℝ := Real.log (Real.log (Real.log (Real.log x)))

/-- Keep the power of the third logarithm from the prime product before passing to `logFour`. -/
private noncomputable abbrev logThreePow (x : ℝ) : ℝ :=
  Real.log (Real.log (Real.log x)) ^ (1 / 8 : ℝ)

private noncomputable def productConstant : ℝ :=
  (4 : ℝ) ^ (1 / 8 : ℝ) * Real.exp (4 * (135 + eulerError))

private lemma prime_product_le {x y : ℝ} (hy : Real.exp 4 ≤ y)
    (hlog : Real.log (Real.log (Real.log x)) = 4 * Real.log y) :
    (∏ p ∈ smallPrimes y, (1 - (p : ℝ)⁻¹)) ≤ productConstant / logThreePow x := by
  let four_gt_one : Fact (1 < 4) := ⟨by decide⟩
  let u := Real.log y
  have hu : 1 ≤ u := by
    have h := Real.log_le_log (Real.exp_pos (4 : ℝ)) hy
    rw [Real.log_exp] at h
    dsimp [u]
    linarith
  have hu0 : 0 < u := by linarith
  have hfac : (4 : ℕ).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  have h := progression_reciprocal_sum_lower hfac Nat.prime_two (by decide) hy
  change Real.log u / (2 * (4 : ℝ)) - (135 + eulerError) * 4 ≤
    ∑ p ∈ smallPrimes y, (p : ℝ)⁻¹ at h
  calc
    _ ≤ Real.exp (-∑ p ∈ smallPrimes y, (p : ℝ)⁻¹) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      apply prod_le_prod₀
      · intro p hp
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀
          (by exact_mod_cast (mem_smallPrimes hp).2.1.one_le))
      · intro p _
        simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
    _ ≤ Real.exp (4 * (135 + eulerError) + (-(1 / 8 : ℝ)) * Real.log u) := by
      apply Real.exp_le_exp.mpr
      linarith only [h]
    _ = Real.exp (4 * (135 + eulerError)) * (u ^ (1 / 8 : ℝ))⁻¹ := by
      rw [Real.exp_add, mul_comm (-(1 / 8 : ℝ)), ← Real.rpow_def_of_pos hu0,
        Real.rpow_neg hu0.le]
    _ = _ := by
      change _ = productConstant / (Real.log (Real.log (Real.log x))) ^ (1 / 8 : ℝ)
      rw [hlog, Real.mul_rpow (by norm_num) hu0.le]
      unfold productConstant
      field_simp

private lemma totient_le_of_smallPrimes_dvd {y : ℝ} {m : ℕ}
    (hm : ∀ p ∈ smallPrimes y, p ∣ m) :
    (m.totient : ℝ) ≤ m * (∏ p ∈ smallPrimes y, (1 - (p : ℝ)⁻¹)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have H := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors m)
  push_cast at H
  rw [H]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  apply prod_le_prod_of_subset_of_le_one₀
  · intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_smallPrimes hp).2.1, hm p hp, hm0⟩
  · intro p hp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).one_le))
  · intro p _ _
    exact sub_le_self _ (by positivity)

open Classical in
private lemma filtered_count_le {f : ℝ → ℝ}
    (hpos : ∀ x, 0 < x → 0 < f x) (hmono : MonotoneOn f (Set.Ioi 0))
    {x y C : ℝ} (hx : 1 ≤ x) (hlog : 0 < logThreePow x)
    (hcard : ((exceptions x y).card : ℝ) ≤ C * (x * f x / logThreePow x))
    (hprod : (∏ p ∈ smallPrimes y, (1 - (p : ℝ)⁻¹)) ≤ productConstant / logThreePow x) :
    ((((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ) ≤
      (C + productConstant * ∑' n : ℕ, (1 : ℝ) / (n + 1) ^ 2) * (x * f x / logThreePow x) := by
  let I := Icc 1 ⌊x⌋₊
  let F := I.filter fun n : ℕ => (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)
  let E := exceptions x y
  let A := ∑' n : ℕ, (1 : ℝ) / (n + 1) ^ 2
  let w := f x * productConstant / logThreePow x
  have hx0 : 0 < x := by linarith
  have hw : 0 ≤ w := by
    have hfx := hpos x hx0
    dsimp [w, productConstant]
    positivity
  have hsub : F ⊆ E ∪ (F \ E) := fun n hn => by
    by_cases he : n ∈ E
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn, he⟩)
  have hgood (n : ℕ) (hn : n ∈ F \ E) :
      1 ≤ w * ((ArithmeticFunction.sigma 1 n : ℝ) / n) := by
    obtain ⟨⟨hnI, hnφ⟩, hnE⟩ :=
      And.imp (fun h => mem_filter.mp h) id (mem_sdiff.mp hn)
    have hposn : 0 < (n : ℝ) := by
      exact_mod_cast (zero_lt_one.trans_le (mem_Icc.mp hnI).1)
    have hnx : (n : ℝ) ≤ x :=
      ((Nat.cast_le (α := ℝ)).mpr (mem_Icc.mp hnI).2).trans (Nat.floor_le hx0.le)
    have hf := hpos (n : ℝ) hposn
    have hfx := hmono hposn hx0 hnx
    have hm : ∀ p ∈ smallPrimes y, p ∣ ArithmeticFunction.sigma 1 n := by
      intro p hp
      by_contra h
      exact hnE (mem_filter.mpr ⟨hnI, p, hp, h⟩)
    calc
      _ = f n * ((n : ℝ) / f n) / n := by field_simp [hf.ne', hposn.ne']
      _ ≤ f x * ((ArithmeticFunction.sigma 1 n : ℝ) *
          (productConstant / logThreePow x)) / n := by
        have hh := (totient_le_of_smallPrimes_dvd hm).trans
          (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
        exact div_le_div_of_nonneg_right
          (mul_le_mul hfx (hnφ.trans hh) (by positivity) (hpos x hx0).le) hposn.le
      _ = _ := by dsimp [w]; ring
  have hsum : ((F \ E).card : ℝ) ≤ w * (A * x) := by
    calc
      _ = ∑ _n ∈ F \ E, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ F \ E, w * ((ArithmeticFunction.sigma 1 n : ℝ) / n) := sum_le_sum hgood
      _ ≤ ∑ n ∈ I, w * ((ArithmeticFunction.sigma 1 n : ℝ) / n) :=
        sum_le_sum_of_subset_of_nonneg ((sdiff_subset).trans (filter_subset ..))
          (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (MathlibExt.NumberTheory.AmicableWanted.sum_sigma_div_lt x hx).le hw
  have hle : (F.card : ℝ) ≤ (E.card : ℝ) + ((F \ E).card : ℝ) :=
    by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change (F.card : ℝ) ≤ (C + productConstant * A) * (x * f x / logThreePow x)
  have heq : w * (A * x) = productConstant * A * (x * f x / logThreePow x) := by
    dsimp [w]
    ring
  linarith only [hle, hcard, hsum, heq, add_mul C (productConstant * A) (x * f x / logThreePow x)]

private lemma eventually_count_le_logThreePow (f : ℝ → ℝ) (hpos : ∀ x, 0 < x → 0 < f x)
    (hmono : MonotoneOn f (Set.Ioi 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop,
      ((((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ) ≤
        C * (x * f x / logThreePow x) := by
  obtain ⟨C, hC, hsieve⟩ := card_free_of_prime_set_le_exp_neg_sum_inv
  let t (x : ℝ) := Real.log (Real.log x)
  let y (x : ℝ) := (t x) ^ (1 / 4 : ℝ)
  have ht : Tendsto t atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hy : Tendsto y atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp ht
  have hlog₃ := Real.tendsto_log_atTop.comp ht
  have hlog_y := ((isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).comp_tendsto ht).bound
    (show (0 : ℝ) < 1 by norm_num)
  let A := ∑' n : ℕ, (1 : ℝ) / (n + 1) ^ 2
  let B := (C + 2) / f 1
  have h1 := hpos 1 (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 ≤ A := tsum_nonneg fun _ => by positivity
  have hP : 0 < productConstant := by unfold productConstant; positivity
  refine ⟨B + productConstant * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (Real.exp 4)), ht.eventually_ge_atTop 1,
    hy.eventually_ge_atTop (max 2 (max (Real.exp 4) (2 * (137 + eulerError)))),
    hlog₃.eventually_ge_atTop 1, hlog_y] with x hx ht₁ hy₁ h₃ hly
  have h₃' : 1 ≤ Real.log (t x) := h₃
  have h₄ : 0 < logThreePow x := Real.rpow_pos_of_pos (zero_lt_one.trans_le h₃') _
  have hx1 := (le_max_left _ _).trans hx
  have hx4 := (le_max_right _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ht0 : 0 < t x := zero_lt_one.trans_le ht₁
  have hy2 := (le_max_left _ _).trans hy₁
  have hy4 := (le_max_left _ _).trans ((le_max_right _ _).trans hy₁)
  have hylarge := (le_max_right _ _).trans ((le_max_right _ _).trans hy₁)
  have hy0 : 0 < y x := by linarith
  have hpow : y x ^ 4 = t x := by
    change ((t x) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = t x
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hlogeq : Real.log (Real.log (Real.log x)) = 4 * Real.log (y x) := by
    change Real.log (t x) = 4 * Real.log ((t x) ^ (1 / 4 : ℝ))
    rw [Real.log_rpow ht0]
    ring
  have hlogyle : logThreePow x ≤ y x := by
    change ‖Real.log (t x)‖ ≤ 1 * ‖y x‖ at hly
    rw [one_mul, Real.norm_of_nonneg hy0.le] at hly
    exact (Real.rpow_le_self_of_one_le h₃' (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans
      ((Real.le_norm_self _).trans hly)
  have hcards := card_exceptions_le hC hsieve hx4 hy2 hpow hylarge
  have hcard : ((exceptions x (y x)).card : ℝ) ≤ B * (x * f x / logThreePow x) := by
    have hC0 : 0 ≤ C + 2 := by linarith
    have hfx : f 1 ≤ f x := hmono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hx0) hx1
    calc
      _ ≤ (C + 2) * x / y x := hcards
      _ ≤ (C + 2) * x / logThreePow x :=
        div_le_div_of_nonneg_left (by positivity) h₄ hlogyle
      _ = B * (x * f 1 / logThreePow x) := by dsimp [B]; field_simp [h1.ne']
      _ ≤ _ := by gcongr
  exact filtered_count_le hpos hmono hx1 h₄ hcard (prime_product_le hy4 hlogeq)

/-- The saved power of `log₃ x` dominates `log₄ x`, even after multiplying by any fixed factor. -/
private lemma eventually_count_le (f : ℝ → ℝ) (hpos : ∀ x, 0 < x → 0 < f x)
    (hmono : MonotoneOn f (Set.Ioi 0)) (k : ℝ) (hk : 0 < k) :
    ∀ᶠ x in atTop,
      ((((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ) ≤
        k * (x * f x / logFour x) := by
  obtain ⟨B, hB, hb⟩ := eventually_count_le_logThreePow f hpos hmono
  have h := Real.tendsto_log_atTop
  have h₃ : Tendsto (fun x => Real.log (Real.log (Real.log x))) atTop atTop := h.comp (h.comp h)
  have hsmall := ((isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).comp_tendsto h₃).bound
    (div_pos hk hB)
  filter_upwards [hb, hsmall, eventually_gt_atTop (0 : ℝ), h₃.eventually_gt_atTop 0,
    (h.comp h₃).eventually_gt_atTop 0] with x hx hratio hx₀ h₃x h₄x
  have hs : 0 < logThreePow x := Real.rpow_pos_of_pos h₃x _
  change ‖logFour x‖ ≤ k / B * ‖logThreePow x‖ at hratio
  change 0 < logFour x at h₄x
  rw [Real.norm_of_nonneg h₄x.le, Real.norm_of_nonneg hs.le] at hratio
  have hcoef : B / logThreePow x ≤ k / logFour x := by
    apply (div_le_div_iff₀ hs h₄x).mpr
    calc
      _ ≤ B * (k / B * logThreePow x) := mul_le_mul_of_nonneg_left hratio hB.le
      _ = _ := by field_simp
  calc
    _ ≤ B * (x * f x / logThreePow x) := hx
    _ = (B / logThreePow x) * (x * f x) := by ring
    _ ≤ (k / logFour x) * (x * f x) :=
      mul_le_mul_of_nonneg_right hcoef (mul_nonneg hx₀.le (hpos x hx₀).le)
    _ = _ := by ring


-- Compare shifts 1/log x and exp(-205p)/log log x. The logarithm of their ratio
-- incurs a loss of 205p before division by the totient, hence only a bounded loss afterward.
private lemma interval_mass (p : ℕ) (hp : p.Prime) (x : ℝ) (hx : Real.exp p ≤ x)
    (hlarge : (p : ℝ) < Real.log (Real.log x)) :
    (Real.log (Real.log x) - Real.log (Real.log (Real.log x))) / ((p : ℝ) - 1) -
      (2 * eulerError + 423) ≤ ∑ r ∈ sievePrimes p x (Real.log x), (r : ℝ)⁻¹ := by
  let factPrimeGtOne : Fact (1 < p) := ⟨hp.one_lt⟩
  let neZeroPrime : NeZero p := ⟨hp.ne_zero⟩
  let y := Real.log x
  let a := y⁻¹
  let b := Real.exp (-205 * p) / Real.log y
  have hx0 := (Real.exp_pos (p : ℝ)).trans_le hx
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpy : (p : ℝ) ≤ y := (Real.le_log_iff_exp_le hx0).mpr hx
  have hy : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hx1 := (Real.one_lt_exp_iff.mpr (show (0 : ℝ) < p by linarith)).trans_le hx
  have hlogy : 1 ≤ Real.log y := by change _ < Real.log y at hlarge; linarith
  have hl0 : 0 < Real.log y := by linarith
  have ha : 0 < a := inv_pos.mpr hy0
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hy
  have hb : 0 < b := div_pos (Real.exp_pos _) hl0
  have hprod : b * Real.log y = Real.exp (-205 * p) := div_mul_cancel₀ _ hl0.ne'
  have hscale : b ≤ Real.exp (-205 * p) := div_le_self (Real.exp_pos _).le hlogy
  have hscale1 : Real.exp (-205 * p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hM : 0 ≤ ∑ r ∈ sievePrimes p x y, (r : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have hE : 0 ≤ eulerError := tsum_nonneg fun _ => by positivity
  have hφ : 0 < (p : ℝ) - 1 := by linarith
  have hmain : (Real.log b - Real.log a) / ((p : ℝ) - 1) ≤
      (∑ r ∈ sievePrimes p x y, (r : ℝ)⁻¹) + 2 * eulerError + 13 := by
    by_cases hab : a ≤ b
    · have hdiff := primeMass_diff hp.primeFactors hp (s := 1 + a) (u := 1 + b) (by linarith)
        (by linarith) (by linarith [hscale.trans hscale1]) (by linarith)
      have htr := truncated_mass (p := p) hx1 hy ha ha1 hb
        (by simp [a, y, Real.exp_log hx0]) (hprod.le.trans hscale1)
      simp only [add_sub_cancel_left, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
        Nat.cast_one] at hdiff
      linarith only [hdiff, htr]
    · have hh := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hb
        (le_of_not_ge hab))) hφ.le
      linarith only [hM, hE, hh]
  have hcost : (205 * p : ℝ) / ((p : ℝ) - 1) ≤ 410 := (div_le_iff₀ hφ).mpr (by linarith)
  rw [show Real.log b = -205 * p - Real.log (Real.log y) by
    simp [b, Real.log_div (Real.exp_pos _).ne' hl0.ne'],
    show Real.log a = -Real.log y from Real.log_inv y] at hmain
  change (Real.log y - Real.log (Real.log y)) / _ - _ ≤ _
  linarith only [hmain, hcost, show (-205 * p - Real.log (Real.log y) - -Real.log y) /
    ((p : ℝ) - 1) = (Real.log y - Real.log (Real.log y)) / ((p : ℝ) - 1) -
    205 * p / ((p : ℝ) - 1) by ring]

-- When log log x is no larger than p, the trivial count suffices with an absolute constant.
private lemma trivial_range {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : Real.exp p ≤ x)
    (hsmall : Real.log (Real.log x) ≤ p) :
    (((Icc 1 ⌊x⌋₊).filter fun n => ¬ p ∣ ArithmeticFunction.sigma 1 n).card : ℝ) ≤
      Real.exp 3 * x * (Real.log (Real.log x) / Real.log x) ^ (1 / ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 := (Real.exp_pos (p : ℝ)).trans_le hx
  have hl : (p : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hlt : 0 < Real.log x := by linarith
  have hll : (1 : ℝ) / 2 ≤ Real.log (Real.log x) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (hp2.trans hl)
    linarith [Real.log_two_gt_d9]
  have hllpos : 0 < Real.log (Real.log x) := by linarith
  have hlll : -1 ≤ Real.log (Real.log (Real.log x)) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hll
    rw [one_div, Real.log_inv] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hden : 0 < (p : ℝ) - 1 := by linarith
  have hfactor : 1 ≤ Real.exp 3 * (Real.log (Real.log x) / Real.log x) ^
      (1 / ((p : ℝ) - 1)) := by
    rw [Real.rpow_def_of_pos (div_pos hllpos hlt), ← Real.exp_add, Real.one_le_exp_iff,
      Real.log_div hllpos.ne' hlt.ne', ← div_eq_mul_one_div]
    have hh : -3 ≤ (Real.log (Real.log (Real.log x)) - Real.log (Real.log x)) / ((p : ℝ) - 1) :=
      (le_div_iff₀ hden).mpr (by linarith)
    linarith
  have hcount : (((Icc 1 ⌊x⌋₊).filter fun n => ¬ p ∣ ArithmeticFunction.sigma 1 n).card : ℝ) ≤ x :=
    ((Nat.cast_le (α := ℝ)).mpr (card_le_card (filter_subset ..))).trans
      (by simpa [Nat.card_Icc] using Nat.floor_le hx0.le)
  exact hcount.trans ((le_mul_of_one_le_right hx0.le hfactor).trans_eq (by ring))

end MetaMathlibExt.card_totient_sigma_ge_div_isBigO

namespace MetaMathlibExt

open card_totient_sigma_ge_div_isBigO in
/-- **Integers whose sum of divisors is not divisible by $p$.** There is an absolute constant
$C > 0$ such that for every prime $p$ and every real $x \ge e^p$, the number of integers $n$ with
$1 \le n \le x$ for which $p$ does not divide the sum of divisors $\sigma(n)$ is at most
$C x (\log \log x / \log x)^{1/(p-1)}$.

Source: Anup B. Dixit and Saunak Bhattacharjee, *On the Distribution of φ(σ(n))*,
INTEGERS 24 (2024), Article A65, Lemma 3 (`integers-2024-A65-lem-3`). -/
public theorem card_not_dvd_sigma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ x : ℝ, Real.exp p ≤ x →
      ((((Finset.Icc 1 ⌊x⌋₊).filter fun n => ¬ p ∣ ArithmeticFunction.sigma 1 n).card : ℕ) :
          ℝ) ≤
        C * x * (Real.log (Real.log x) / Real.log x) ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
  let B := 2 * eulerError + 423
  obtain ⟨A, hA, hsieve⟩ := card_free_of_prime_set_le_exp_neg_sum_inv
  refine ⟨max (Real.exp 3) (A * Real.exp B + 2), (Real.exp_pos _).trans_le (le_max_left ..),
    fun p hp x hx => ?_⟩
  have hx0 := (Real.exp_pos (p : ℝ)).trans_le hx
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl := (Real.le_log_iff_exp_le hx0).mpr hx
  have hl2 : 2 ≤ Real.log x := hp2.trans hl
  have hl0 : 0 < Real.log x := by linarith
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (show (0 : ℝ) < p by linarith)).trans_le hx
  have hden : 0 < (p : ℝ) - 1 := by linarith
  let b := Real.log (Real.log x) / Real.log x
  let e := 1 / ((p : ℝ) - 1)
  have hll0 := Real.log_pos (show 1 < Real.log x by linarith)
  have hb : 0 < b := div_pos hll0 hl0
  have he : 0 < e := one_div_pos.mpr hden
  have hbpow := Real.rpow_pos_of_pos hb e
  change _ ≤ _ * x * b ^ e
  by_cases h : Real.log (Real.log x) ≤ p
  · exact (trivial_range hp hx h).trans (by gcongr; exact le_max_left ..)
  have hll1 : 1 ≤ Real.log (Real.log x) := by linarith [lt_of_not_ge h]
  have hmass' := interval_mass p hp x hx (lt_of_not_ge h)
  change _ - B ≤ _ at hmass'
  have hsign : Real.exp (-∑ r ∈ sievePrimes p x (Real.log x), (r : ℝ)⁻¹) ≤ Real.exp B * b ^ e := by
    rw [Real.rpow_def_of_pos hb, ← Real.exp_add, Real.exp_le_exp]
    dsimp [b, e]
    rw [Real.log_div hll0.ne' hl0.ne', ← div_eq_mul_one_div]
    linarith only [hmass', sub_div (Real.log (Real.log x)) (Real.log (Real.log (Real.log x)))
      ((p : ℝ) - 1), sub_div (Real.log (Real.log (Real.log x))) (Real.log (Real.log x))
      ((p : ℝ) - 1)]
  have htail : 1 / Real.log x ≤ b ^ e := calc
    _ ≤ b := div_le_div_of_nonneg_right hll1 hl0.le
    _ ≤ _ := Real.self_le_rpow_of_le_one hb.le ((div_le_one hl0).mpr (Real.log_le_self hl0.le))
      ((one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (p : ℝ) - 1 by linarith)).trans_eq
        (by norm_num))
  calc
    _ ≤ _ := single_prime_sieve hsieve p hx1 hl2
    _ ≤ A * x * (Real.exp B * b ^ e) + 2 * x * b ^ e := by
      rw [div_eq_mul_one_div (2 * x)]
      gcongr
    _ = (A * Real.exp B + 2) * x * b ^ e := by ring
    _ ≤ _ := by gcongr; exact le_max_right ..

/-- **How often $\varphi(\sigma(n)) \ge n / f(n)$.** Write $\log_k$ for the $k$-fold iterated
natural logarithm, so $\log_3 x = \log \log \log x$, and let $\varphi$ be Euler's totient function
and $\sigma$ the sum of divisors. Let $f$ be a real function that is positive and non-decreasing
on $(0, \infty)$ with $f(x) = o(\log_4 x)$ as $x \to \infty$, and let $P_f(x)$ be the number of
integers $n$ with $1 \le n \le x$ and $\varphi(\sigma(n)) \ge n / f(n)$. Then, as $x \to \infty$,
$$
P_f(x) = O\left(\frac{x f(x)}{\log_4 x} +
\frac{x \log_3 x}{(\log x)^{1/\log_3 x} \log_4 x}\right)
$$
and $P_f(x) = o(x)$.

Source: Anup B. Dixit and Saunak Bhattacharjee, *On the Distribution of φ(σ(n))*,
INTEGERS 24 (2024), Article A65, Theorem 2 (`integers-2024-A65-thm-2`). -/
public theorem card_totient_sigma_ge_div_isBigO (f : ℝ → ℝ)
    (hpos : ∀ x, 0 < x → 0 < f x) (hmono : MonotoneOn f (Set.Ioi 0))
    (hf : f =o[atTop] fun x => Real.log (Real.log (Real.log (Real.log x)))) :
    ((fun x : ℝ => ((((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ))
      =O[atTop] fun x =>
        x * f x / Real.log (Real.log (Real.log (Real.log x))) +
          x * Real.log (Real.log (Real.log x)) /
            (Real.log x ^ (1 / Real.log (Real.log (Real.log x))) *
              Real.log (Real.log (Real.log (Real.log x))))) ∧
    ((fun x : ℝ => ((((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ))
      =o[atTop] fun x => x) := by
  have hbound := card_totient_sigma_ge_div_isBigO.eventually_count_le f hpos hmono 1 zero_lt_one
  simp only [one_mul] at hbound
  have h₂ := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h₃ : Tendsto (fun x => Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp h₂
  have h₄ : Tendsto (fun x => Real.log (Real.log (Real.log (Real.log x)))) atTop atTop :=
    Real.tendsto_log_atTop.comp h₃
  have hpos₁ := Real.tendsto_log_atTop.eventually_gt_atTop 0
  have hpos₃ := h₃.eventually_gt_atTop 0
  have hpos₄ := h₄.eventually_gt_atTop 0
  constructor
  · apply IsBigO.of_bound 1
    filter_upwards [hbound, eventually_gt_atTop (0 : ℝ), hpos₁, hpos₃, hpos₄]
      with x hb hx h₁ h₃ h₄
    have hfx := hpos x hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [one_mul]
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  · refine IsLittleO.of_bound fun c hc => ?_
    have hb := hf.bound hc
    filter_upwards [hbound, hb, eventually_gt_atTop (0 : ℝ), hpos₄] with x h hx' hx h₄
    have hfx := hpos x hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hx.le]
    rw [Real.norm_of_nonneg hfx.le, Real.norm_of_nonneg h₄.le] at hx'
    have hdiv := (div_le_iff₀ h₄).mpr hx'
    calc
      _ ≤ x * f x / Real.log (Real.log (Real.log (Real.log x))) := h
      _ = x * (f x / Real.log (Real.log (Real.log (Real.log x)))) := by ring
      _ ≤ x * c := mul_le_mul_of_nonneg_left hdiv hx.le
      _ = c * x := mul_comm _ _

/-- **Upper bound for the number of $n$ with $\varphi(\sigma(n)) \ge c n$.** Write $\log_k$ for
the $k$-fold iterated natural logarithm, so $\log_3 x = \log \log \log x$, and let $\varphi$ be
Euler's totient function and $\sigma$ the sum of divisors. For every real $c > 0$ there is a
constant $C$ such that for all sufficiently large $x$, the number of integers $n$ with
$1 \le n \le x$ and $\varphi(\sigma(n)) \ge c n$ is at most
$$
\frac{\pi^2 x}{6 c \log_4 x} +
C \, \frac{x \log_3 x}{(\log x)^{1/\log_3 x} \log_4 x}.
$$

The bound is only claimed for large $x$ since it needs $\log_4 x > 0$, that is, $x > e^{e^e}$.

Source: Anup B. Dixit and Saunak Bhattacharjee, *On the Distribution of φ(σ(n))*,
INTEGERS 24 (2024), Article A65, Theorem 1 (`integers-2024-A65-thm-1`). -/
public theorem card_totient_sigma_ge_mul_le (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ x in atTop,
      ((((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          c * n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ) ≤
        Real.pi ^ 2 * x / (6 * c * Real.log (Real.log (Real.log (Real.log x)))) +
          C * (x * Real.log (Real.log (Real.log x)) /
            (Real.log x ^ (1 / Real.log (Real.log (Real.log x))) *
              Real.log (Real.log (Real.log (Real.log x))))) := by
  obtain h := card_totient_sigma_ge_div_isBigO.eventually_count_le (fun _ => c⁻¹)
    (fun _ _ => inv_pos.mpr hc) monotoneOn_const (Real.pi ^ 2 / 6) (by positivity)
  refine ⟨0, ?_⟩
  filter_upwards [h] with x hx
  simp only [div_inv_eq_mul, mul_comm _ c] at hx
  rw [zero_mul, add_zero]
  exact hx.trans_eq (by ring)

-- Clamp the logarithm to get a positive monotone threshold on the entire positive axis.
-- Its iterates agree with the unmodified logarithms past a fixed cutoff.
private noncomputable def positiveLog (x : ℝ) : ℝ := max 1 (Real.log (max 1 x))

private theorem positiveLog_mono : Monotone positiveLog := by
  intro x y hxy
  exact max_le_max_left _ (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))
    (max_le_max_left _ hxy))

private theorem positiveLog_iterate_eventually (k : ℕ) :
    (positiveLog^[k]) =ᶠ[atTop] (Real.log^[k]) ∧ Tendsto (Real.log^[k]) atTop atTop := by
  induction k with
  | zero => exact ⟨EventuallyEq.rfl, tendsto_id⟩
  | succ k ih =>
    have ht := Real.tendsto_log_atTop.comp ih.2
    constructor
    · filter_upwards [ih.1, ih.2.eventually_ge_atTop 1, ht.eventually_ge_atTop 1]
        with x heq hx hy
      change 1 ≤ Real.log (Real.log^[k] x) at hy
      simp only [Function.iterate_succ_apply', heq, positiveLog, max_eq_right hx, max_eq_right hy]
    · change Tendsto (fun x => Real.log^[k+1] x) atTop atTop
      simpa only [Function.iterate_succ_apply', Function.comp_def] using ht

/-- **Exceptions to $\varphi(\sigma(n)) \le n / \log_5 n$.** Write $\log_k$ for the $k$-fold
iterated natural logarithm, and let $\varphi$ be Euler's totient function and $\sigma$ the sum of
divisors. The number of integers $n$ with $1 \le n \le x$ and $\varphi(\sigma(n)) > n / \log_5 n$
is $O(x \log_5 x / \log_4 x)$ as $x \to \infty$.

The finitely many small $n$ for which $\log_5 n$ is not a positive real are absorbed by the
$O$-term.

Source: Anup B. Dixit and Saunak Bhattacharjee, *On the Distribution of φ(σ(n))*,
INTEGERS 24 (2024), Article A65, Corollary 1 (`integers-2024-A65-cor-1`). -/
public theorem card_totient_sigma_gt_div_log_five_isBigO :
    (fun x : ℝ => ((((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
        (n : ℝ) / Real.log (Real.log (Real.log (Real.log (Real.log n)))) <
          (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)).card : ℕ) : ℝ))
      =O[atTop] fun x =>
        x * Real.log (Real.log (Real.log (Real.log (Real.log x)))) /
          Real.log (Real.log (Real.log (Real.log x))) := by
  let f := positiveLog^[5]
  let l₄ := Real.log^[4]
  let l₅ := Real.log^[5]
  have hpos (x : ℝ) (_ : 0 < x) : 0 < f x :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm : Monotone f := positiveLog_mono.iterate 5
  have count := card_totient_sigma_ge_div_isBigO.eventually_count_le f hpos (hm.monotoneOn _) 1
    zero_lt_one
  have hcut : f =ᶠ[atTop] l₅ := (positiveLog_iterate_eventually 5).1
  obtain ⟨A,hA⟩ := eventually_atTop.1 hcut
  obtain ⟨N,hN⟩ := exists_nat_gt A
  let big (x : ℝ) := (Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
    (n : ℝ) / f n ≤ (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)
  let exc (x : ℝ) := (Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
    (n : ℝ) / l₅ n < (Nat.totient (ArithmeticFunction.sigma 1 n) : ℝ)
  have cover (x : ℝ) : (exc x).card ≤ N + (big x).card := by
    have sub : exc x ⊆ range N ∪ big x := by
      intro n hn
      obtain ⟨hn',hn''⟩ := mem_filter.mp hn
      by_cases h : n < N
      · exact mem_union_left _ (mem_range.mpr h)
      · have hnA : A ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast Nat.le_of_not_gt h)
        exact mem_union_right _ (mem_filter.mpr ⟨hn', by rw [hA n hnA]; exact hn''.le⟩)
    exact (card_le_card sub).trans (by simpa using card_union_le (range N) (big x))
  have h₄ := (positiveLog_iterate_eventually 4).2
  have h₅ := (positiveLog_iterate_eventually 5).2
  have order : ∀ k : ℕ, ∀ᶠ x : ℝ in atTop, Real.log^[k] x ≤ x := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun _ => le_rfl
    | succ k ih =>
      filter_upwards [ih,(positiveLog_iterate_eventually k).2.eventually_ge_atTop 0] with x hx hk
      rw [Function.iterate_succ_apply']
      exact (Real.log_le_self hk).trans hx
  apply IsBigO.of_bound ((N : ℝ) + 1)
  filter_upwards [count,hcut,h₄.eventually_gt_atTop 0,h₅.eventually_ge_atTop 1,order 4,
    eventually_ge_atTop (0 : ℝ)] with x hc heq hx₄ hx₅ hle hx
  change 0 < l₄ x at hx₄
  change 1 ≤ l₅ x at hx₅
  change l₄ x ≤ x at hle
  change ((big x).card : ℝ) ≤ 1 * (x * f x / l₄ x) at hc
  rw [one_mul,heq] at hc
  change ‖((exc x).card : ℝ)‖ ≤ (N + 1 : ℝ) * ‖x * l₅ x / l₄ x‖
  have hscale : 1 ≤ x * l₅ x / l₄ x := (one_le_div hx₄).mpr
    (hle.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx₅ hx))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans hscale)]
  have hcount : ((exc x).card : ℝ) ≤ N + ((big x).card : ℝ) := by exact_mod_cast cover x
  nlinarith only [hcount, hc, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hscale)]

end MetaMathlibExt
