/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Truncation errors for zeta and its first two derivatives

For `Re s > 1`, we estimate zeta and its first two derivatives using the absolutely
convergent Dirichlet series. For a cutoff `N ≥ 1`, we approximate the tail after `N`
by `F(N)`, where `F` tends to zero at infinity and `F' = -f` for the summand `f`.
On each interval `[n, n+1]` with `n ≥ N`, differentiating `(x-n) f(x) + F(x)` reduces
the error estimate to a bound on `‖f'(x)‖`.
-/

open Filter Asymptotics Real Finset
open scoped Topology

namespace MetaMathlibExt.ZetaTruncation

private theorem step {f F : ℝ → ℂ} {B : ℝ → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (hd : ∀ x : ℝ, 1 ≤ x → ∃ u : ℂ, ∃ v : ℝ, HasDerivAt f u x ∧
      HasDerivAt F (-f x) x ∧ HasDerivAt B (-v) x ∧ ‖u‖ ≤ v) :
    ‖f (a + 1) + F (a + 1) - F a‖ ≤ B a - B (a + 1) := by
  let g (x : ℝ) := (↑(x - a) : ℂ) * f x + F x - F a
  let H (x : ℝ) := B a - B x
  have aux (x : ℝ) (hx : x ∈ Set.Icc a (a + 1)) :
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ H x ∧ ‖deriv g x‖ ≤ deriv H x := by
    obtain ⟨u, v, hf, hF, hB, hu⟩ := hd x (ha.trans hx.1)
    have hg : HasDerivAt g (↑(x - a) * u) x := by
      convert (((((hasDerivAt_id' x).sub_const a).ofReal_comp).mul hf).add hF).sub_const
        (F a) using 1
      simp
    have hH : HasDerivAt H v x := by simpa [H] using hB.const_sub (B a)
    refine ⟨hg.differentiableAt, hH.differentiableAt, ?_⟩
    rw [hg.deriv, hH.deriv, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hx.2])).trans hu
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := a) (b := a + 1)
    (f := g) (f' := deriv g) (B := H) (B' := deriv H)
    (fun x hx => (aux x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (aux x (Set.Ico_subset_Icc_self hx)).1.hasDerivAt.hasDerivWithinAt)
    (by simp [g, H]) (fun x hx => (aux x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (aux x (Set.Ico_subset_Icc_self hx)).2.1.hasDerivAt.hasDerivWithinAt)
    (fun x hx => (aux x (Set.Ico_subset_Icc_self hx)).2.2)
    (Set.right_mem_Icc.mpr (by linarith))
  simpa [H, g] using hh

private theorem error {f F : ℝ → ℂ} {B : ℝ → ℝ} {S : ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hd : ∀ x : ℝ, 1 ≤ x → ∃ u : ℂ, ∃ v : ℝ, HasDerivAt f u x ∧
      HasDerivAt F (-f x) x ∧ HasDerivAt B (-v) x ∧ ‖u‖ ≤ v)
    (hF : Tendsto F atTop (𝓝 0)) (hB : ∀ x, 1 ≤ x → 0 ≤ B x)
    (hs : HasSum (fun n : ℕ => f n) S) :
    ‖S - ((∑ n ∈ range (N + 1), f n) + F N)‖ ≤ B N := by
  let A (m : ℕ) := (∑ n ∈ range (m + 1), f n) + F m
  have h (m : ℕ) (hm : N ≤ m) : ‖A m - A N‖ ≤ B N - B m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hi := step (a := m) (by exact_mod_cast hN.trans hm) hd
      have hh : ‖A (m + 1) - A m‖ ≤ B m - B (m + 1) := by
        unfold A
        rw [sum_range_succ _ (m + 1), Nat.cast_add, Nat.cast_one,
          show ∀ x y z w : ℂ, x + y + z - (x + w) = y + z - w by intros; ring]
        exact hi
      rw [← sub_add_sub_cancel (A (m + 1)) (A m) (A N)]
      refine (norm_add_le _ _).trans ?_
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have ht : Tendsto A atTop (𝓝 S) := by
    simpa [A, Function.comp_def] using (hs.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).add (hF.comp tendsto_natCast_atTop_atTop)
  apply le_of_tendsto (ht.sub_const (A N)).norm
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (h m hm).trans (sub_le_self _ (hB _ (by exact_mod_cast hN.trans hm)))

private noncomputable def term (s : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  (↑(log x) : ℂ) ^ j * (x : ℂ) ^ (-s)

private theorem term_sum {s : ℂ} (hs : 1 < s.re) (j : ℕ) :
    HasSum (fun n : ℕ => term s j n) ((-1) ^ j * iteratedDeriv j riemannZeta s) := by
  have he : LSeries 1 =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with z hz using LSeries_one_eq_riemannZeta hz
  have ha : LSeries.abscissaOfAbsConv 1 < (s.re : EReal) := by
    rw [LSeries.abscissaOfAbsConv_one, ← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hs
  rw [← he.iteratedDeriv_eq j, LSeries_iteratedDeriv j ha, ← mul_assoc, ← mul_pow]
  norm_num
  have ht : LSeriesSummable (LSeries.logMul^[j] 1) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [LSeries.abscissaOfAbsConv_logPowMul])
  refine ht.hasSum.congr_fun ?_
  intro n
  have hpow (m : ℕ) : (LSeries.logMul^[m] 1) n = (↑(log n) : ℂ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
      simp [Complex.natCast_log]
  by_cases hn : n = 0
  · have hz : -s ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hs; linarith)
    simp [hn, term, Complex.zero_cpow hz]
  rw [LSeries.term_of_ne_zero hn, hpow, term, Complex.cpow_neg, Complex.ofReal_natCast,
    div_eq_mul_inv]

private theorem decay {s : ℂ} (hs : 1 < s.re) (j : ℕ) :
    Tendsto (fun x : ℝ => (↑x : ℂ) ^ (1 - s) * ↑(log x) ^ j) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply ((isLittleO_log_rpow_rpow_atTop (↑j : ℝ) (sub_pos.mpr hs)).tendsto_div_nhds_zero).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [sub_zero, norm_mul, norm_pow, Complex.norm_of_nonneg (log_nonneg hx),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.sub_re, Complex.one_re,
    ← neg_sub s.re 1, rpow_neg (by linarith), rpow_natCast, div_eq_mul_inv, mul_comm]

private theorem term_derivative {s : ℂ} (hs : 1 < s.re) (j : ℕ) {x d : ℝ} (hx : 1 ≤ x)
    (hd : HasDerivAt (fun t => log t ^ j) (d / x) x) (hd' : 0 ≤ d) :
    ∃ u, HasDerivAt (term s j) u x ∧ ‖u‖ ≤ (d + ‖s‖ * log x ^ j) / x ^ 2 := by
  have hx' : 0 < x := by linarith
  have hc : (x : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff, hx']
  have hh := ((hasDerivAt_id' (x : ℂ)).cpow_const (c := -s) hc).comp_ofReal
  have ht := hd.ofReal_comp.mul hh
  simp only [Complex.ofReal_pow, mul_one] at ht
  refine ⟨_, ht, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_of_nonneg (div_nonneg hd' hx'.le),
      Complex.norm_of_nonneg (log_nonneg hx),
      Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.sub_re, Complex.neg_re, Complex.one_re]
    have ha : x ^ (-s.re) ≤ x⁻¹ := by
      rw [rpow_neg hx'.le]
      exact inv_anti₀ hx' (by simpa using rpow_le_rpow_of_exponent_le hx hs.le)
    have hb : x ^ (-s.re - 1) ≤ (x ^ 2)⁻¹ := by
      rw [← rpow_natCast, ← rpow_neg hx'.le]
      exact rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
    have hl := log_nonneg hx
    calc
      _ ≤ d / x * x⁻¹ + log x ^ j * (‖s‖ * (x ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

private theorem initial {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    ‖∑ n ∈ range (N + 1), term s j n‖ ≤ log 1 ^ j + log N ^ (j + 1) := by
  have hz : -s ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hs; linarith)
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc, ← sum_erase_add _ _ (left_mem_Icc.mpr hN)] at h
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_one, inv_one] at h
  have he : range (N + 1) = insert 0 (Icc 1 N) := by ext; simp; omega
  rw [he, sum_insert (by simp), ← sum_erase_add _ _ (left_mem_Icc.mpr hN)]
  have h0 : term s j 0 = 0 := by simp [term, Complex.zero_cpow hz]
  have h1 : ‖term s j 1‖ = log 1 ^ j := by simp [term, norm_pow]
  rw [Nat.cast_zero, h0, zero_add, Nat.cast_one, add_comm, pow_succ]
  refine (norm_add_le _ _).trans (add_le_add h1.le ((norm_sum_le _ _).trans ?_))
  have hl := log_natCast_nonneg N
  refine le_trans (b := log N ^ j * ∑ i ∈ (Icc 1 N).erase 1, (i : ℝ)⁻¹) ?_
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp (mem_erase.mp hn).2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  rw [term, norm_mul, norm_pow, Complex.norm_of_nonneg (log_natCast_nonneg n),
    Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re, rpow_neg hn0.le]
  have hnlog := log_natCast_nonneg n
  exact mul_le_mul (pow_le_pow_left₀ hnlog (log_le_log hn0 (by exact_mod_cast hnN)) _)
    (inv_anti₀ hn0 (by simpa using rpow_le_rpow_of_exponent_le hn' hs.le))
    (by positivity) (by positivity)

private theorem trunc_zero {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - ((∑ n ∈ range (N + 1), term s 0 n) +
      (N : ℂ) ^ (1 - s) / (s - 1))‖ ≤ ‖s‖ / N := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  have he := error (S := riemannZeta s) (f := term s 0)
    (F := fun x => (x : ℂ) ^ (1 - s) / (s - 1))
    (B := fun x => ‖s‖ / x) hN
  have hd := decay hs 0
  simp only [pow_zero, mul_one] at hd
  have ht := term_sum hs 0
  simp only [iteratedDeriv_zero, pow_zero, one_mul] at ht
  refine he ?_ (by simpa using hd.div_const (s - 1))
    (fun x hx => div_nonneg (norm_nonneg _) (by linarith)) ht
  intro x hx
  have hp : 0 < x := by linarith
  have hc : (x : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff, hp]
  obtain ⟨u, hu, hv⟩ := term_derivative hs 0 hx (d := 0) (by simp [hasDerivAt_const]) le_rfl
  refine ⟨u, ‖s‖ / x ^ 2, hu, ?_, ?_, by simpa using hv⟩
  · convert (((hasDerivAt_id' (x : ℂ)).cpow_const (c := 1 - s) hc).comp_ofReal.div_const
      (s - 1)) using 1
    simp only [term, pow_zero, one_mul, mul_one, show 1 - s - 1 = -s by ring]
    field_simp
    ring
  · convert (hasDerivAt_const x ‖s‖).div (hasDerivAt_id' x) hp.ne' using 1
    ring

/-- A first-order pole approximation with explicit error throughout `1 < s.re`. -/
public theorem pole {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - s / (s - 1)‖ ≤ ‖s‖ := by
  have h := trunc_zero hs (N := 1) le_rfl
  have hz : -s ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hs; linarith)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  simpa [sum_range_succ, term, Complex.zero_cpow hz,
    show 1 + (s - 1)⁻¹ = s / (s - 1) by field_simp; ring] using h

/-- For `Re s > 1`, truncating the Dirichlet series at any positive integer `N` gives
`‖ζ(s)‖ ≤ 1 + log N + 1 / ‖s - 1‖ + ‖s‖ / N`. -/
public theorem zeta {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s‖ ≤ 1 + log N + 1 / ‖s - 1‖ + ‖s‖ / N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < N := by linarith
  have ha := initial hs hN 0
  norm_num at ha
  have hb : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 / ‖s - 1‖ := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos h0,
      Complex.sub_re, Complex.one_re]
    exact div_le_div_of_nonneg_right (rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
      (norm_nonneg _)
  have ht := trunc_zero hs hN
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans ht)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) le_rfl)

private theorem pow_deriv {s : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x := by
  have hc : (x : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff, hx]
  simpa only [mul_one, show 1 - s - 1 = -s by ring] using
    ((hasDerivAt_id' (x : ℂ)).cpow_const (c := 1 - s) hc).comp_ofReal

/-- A pole term and an explicit error for the first derivative in `1 < s.re`. -/
public theorem first {s : ℂ} (hs : 1 < s.re) :
    ‖deriv riemannZeta s‖ ≤ 1 / ‖s - 1‖ ^ 2 + (1 + ‖s‖) := by
  let F (x : ℝ) := (x : ℂ) ^ (1 - s) * (↑(log x) / (s - 1) + 1 / (s - 1) ^ 2)
  let B (x : ℝ) := (1 + ‖s‖ * (log x + 1)) / x
  have hF : Tendsto F atTop (𝓝 0) := by
    have h := ((decay hs 1).div_const (s - 1)).add ((decay hs 0).div_const ((s - 1) ^ 2))
    simpa only [F, mul_add, ← mul_div_assoc, mul_one, pow_one, pow_zero, zero_div, add_zero] using h
  have hb (x : ℝ) (hx : 1 ≤ x) : 0 ≤ B x := by
    have hl := log_nonneg hx
    have hp : 0 < x := by linarith
    unfold B
    positivity
  have he := error (S := (-1) ^ 1 * iteratedDeriv 1 riemannZeta s) (B := B) (N := 1)
    le_rfl (f := term s 1) (F := F)
  have h : ‖-deriv riemannZeta s - 1 / (s - 1) ^ 2‖ ≤ 1 + ‖s‖ := by
    suffices hd : ∀ x : ℝ, 1 ≤ x → ∃ u : ℂ, ∃ v : ℝ, HasDerivAt (term s 1) u x ∧
        HasDerivAt F (-term s 1 x) x ∧ HasDerivAt B (-v) x ∧ ‖u‖ ≤ v by
      simpa [sum_range_succ, F, B, term, iteratedDeriv_one] using he hd hF hb (term_sum hs 1)
    intro x hx
    have hp : 0 < x := by linarith
    have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hw : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
    have hl := hasDerivAt_log hp.ne'
    obtain ⟨u, hu, hv⟩ := term_derivative hs 1 hx (d := 1) (by simpa [one_div] using hl)
      zero_le_one
    refine ⟨u, (1 + ‖s‖ * log x) / x ^ 2, hu, ?_, ?_, by simpa using hv⟩
    · convert (pow_deriv (s := s) hp).mul
        ((hl.ofReal_comp.div_const (s - 1)).add_const (1 / (s - 1) ^ 2)) using 1
      simp only [term, pow_one, Complex.ofReal_inv]
      rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, Complex.cpow_neg]
      field_simp
      ring
    · convert (((hl.add_const 1).const_mul ‖s‖).const_add 1).div (hasDerivAt_id' x) hp.ne'
        using 1
      field_simp
      ring
  have hh := (norm_sub_norm_le _ _).trans h
  rw [norm_neg, norm_div, norm_pow, norm_one] at hh
  linarith

private noncomputable def secondMain (s : ℂ) (x : ℝ) :=
  (x : ℂ) ^ (1 - s) * ((↑(log x) : ℂ) ^ 2 / (s - 1) + 2 * ↑(log x) / (s - 1) ^ 2 +
    2 / (s - 1) ^ 3)

private theorem second_decay {s : ℂ} (hs : 1 < s.re) : Tendsto (secondMain s) atTop (𝓝 0) := by
  have h := (((decay hs 2).div_const (s - 1)).add
    (((decay hs 1).const_mul 2).div_const ((s - 1) ^ 2))).add
      (((decay hs 0).const_mul 2).div_const ((s - 1) ^ 3))
  simp only [zero_div, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards with x
  unfold secondMain
  ring

private theorem second_deriv {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hp : 0 < x) :
    HasDerivAt (secondMain s) (-term s 2 x) x := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hw : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  have hl := (hasDerivAt_log hp.ne').ofReal_comp
  have hd := (((hl.pow 2).div_const (s - 1)).add
    ((hl.const_mul 2).div_const ((s - 1) ^ 2))).add_const (2 / (s - 1) ^ 3)
  convert (pow_deriv (s := s) hp).mul hd using 1
  · rfl
  simp only [term, Pi.pow_apply, Pi.add_apply, Complex.ofReal_inv]
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, Complex.cpow_neg]
  norm_num
  field_simp
  ring

private theorem second_norm {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 1 ≤ x) :
    ‖secondMain s x‖ ≤ log x ^ 2 / ‖s - 1‖ + 2 * log x / ‖s - 1‖ ^ 2 + 2 / ‖s - 1‖ ^ 3 := by
  rw [secondMain, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.sub_re, Complex.one_re]
  refine (mul_le_of_le_one_left (norm_nonneg _) (rpow_le_one_of_one_le_of_nonpos hx
    (by linarith))).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  norm_num [norm_mul, norm_div, norm_pow, abs_of_nonneg (log_nonneg hx)]

/-- Truncating the twice differentiated Dirichlet series at `N ≥ 1` gives this bound on
the second derivative of zeta to the right of one. -/
public theorem second {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    let H := log N
    ‖deriv (deriv riemannZeta) s‖ ≤ H ^ 3 +
      (H ^ 2 / ‖s - 1‖ + 2 * H / ‖s - 1‖ ^ 2 + 2 / ‖s - 1‖ ^ 3) +
      (2 * (H + 1) + ‖s‖ * (H ^ 2 + 2 * H + 2)) / N := by
  let B (x : ℝ) := (2 * (log x + 1) + ‖s‖ * (log x ^ 2 + 2 * log x + 2)) / x
  have hb (x : ℝ) (hx : 1 ≤ x) : 0 ≤ B x := by
    have hl := log_nonneg hx
    have hp : 0 < x := by linarith
    unfold B
    positivity
  have hd (x : ℝ) (hx : 1 ≤ x) : ∃ u : ℂ, ∃ v : ℝ, HasDerivAt (term s 2) u x ∧
      HasDerivAt (secondMain s) (-term s 2 x) x ∧ HasDerivAt B (-v) x ∧ ‖u‖ ≤ v := by
    have hp : 0 < x := by linarith
    have hl := hasDerivAt_log hp.ne'
    have hv : HasDerivAt (fun t => log t ^ 2) (2 * log x / x) x := by
      convert hl.pow 2 using 1
      norm_num
      ring
    obtain ⟨u, hu, hw⟩ := term_derivative hs 2 hx hv (by linarith [log_nonneg hx])
    refine ⟨u, _, hu, second_deriv hs hp, ?_, hw⟩
    convert (((hl.add_const 1).const_mul 2).add
      (((hv.add (hl.const_mul 2)).add_const 2).const_mul ‖s‖)).div (hasDerivAt_id' x) hp.ne'
      using 1
    simp only [Pi.add_apply]
    field_simp
    ring
  have he := error hN hd (second_decay hs) hb (term_sum hs 2)
  norm_num [iteratedDeriv_succ, iteratedDeriv_one] at he
  have hi := initial hs hN 2
  norm_num at hi
  exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans he)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hi (second_norm hs (by exact_mod_cast hN))))
      le_rfl)

end MetaMathlibExt.ZetaTruncation
