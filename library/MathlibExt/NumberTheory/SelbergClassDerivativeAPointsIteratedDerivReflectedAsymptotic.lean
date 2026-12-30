/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.SumPrimeReciprocals
import MathlibExt.Analysis.Complex.PeriodicEntire
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Derivatives of the reflection of a function in the Selberg class

For a function `F` in the Selberg class, this module defines the degree `F.degree` and proves
`SelbergClassFunction.iteratedDeriv_reflected_asymptotic`: for `k ≥ 1` and `c > 1`, the `k`-th
derivative of the reflected function `w ↦ conj (F (1 - conj w))` is an explicit product of
`(F.degree * log s) ^ k`, Gamma factors, sines and `F s`, up to a relative error
`O(1 / |log s|)`, uniformly for `Re s > c` as `|Im s| → ∞`.

## References

* M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui,
  *On the a-Points of the kth Derivative of an L-Function in the Selberg Class*,
  INTEGERS 24 (2024), Article A11, Section 2 and Lemma 2.
-/

namespace MetaMathlibExt

open Filter Topology Asymptotics

namespace SelbergClassFunction

@[expose] public section

/-- **Degree of a function in the Selberg class.** For a function $F$ in the Selberg class whose
functional equation has Gamma-factor scalings $\lambda_1, \dots, \lambda_r$, the degree of $F$ is
$d_F = 2 \sum_{j=1}^{r} \lambda_j$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Section 2. -/
noncomputable def degree (F : SelbergClassFunction) : ℝ :=
  2 * ∑ j, F.lam j

end

open Complex

/-! ### Behaviour as `|Im s| → ∞` in a half-plane -/

/-- The filter of the points `s` with `Re s > c` and `|Im s| → ∞`. -/
private def ends (c : ℝ) : Filter ℂ := comap (fun s : ℂ ↦ |s.im|) atTop ⊓ 𝓟 {s | c < s.re}

private lemma eventually_ends {c : ℝ} {p : ℂ → Prop} :
    (∀ᶠ s in ends c, p s) ↔ ∃ τ : ℝ, ∀ s : ℂ, c < s.re → τ ≤ |s.im| → p s := by
  simp only [ends, eventually_inf_principal, eventually_comap, eventually_atTop, Set.mem_ofPred_eq]
  exact ⟨fun ⟨τ, h⟩ ↦ ⟨τ, fun s hs hτ ↦ h _ hτ s rfl hs⟩,
    fun ⟨τ, h⟩ ↦ ⟨τ, fun t ht s hst hs ↦ h s hs (hst ▸ ht)⟩⟩

private lemma eventually_ends_le_im (c τ : ℝ) : ∀ᶠ s in ends c, τ ≤ |s.im| :=
  eventually_ends.mpr ⟨τ, fun _ _ h ↦ h⟩

private lemma eventually_ends_lt_re (c : ℝ) : ∀ᶠ s in ends c, c < s.re :=
  eventually_ends.mpr ⟨0, fun _ h _ ↦ h⟩

private lemma eventually_ends_nhds {c : ℝ} {p : ℂ → Prop} (h : ∀ᶠ s in ends c, p s) :
    ∀ᶠ s in ends c, ∀ᶠ w in 𝓝 s, p w := by
  obtain ⟨τ, hτ⟩ := eventually_ends.mp h
  refine eventually_ends.mpr ⟨τ + 1, fun s hs hs' ↦ ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs,
    (isOpen_lt continuous_const (continuous_abs.comp continuous_im)).mem_nhds
      (show τ < |s.im| by linarith)] with w hw hw'
  exact hτ w hw hw'.le

private lemma one_le_norm_log {s : ℂ} (hs : 3 ≤ |s.im|) : 1 ≤ ‖log s‖ := by
  have h := hs.trans (abs_im_le_norm s)
  refine le_trans ?_ (re_le_norm _)
  rw [log_re, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma eventually_one_le_norm_log (c : ℝ) : ∀ᶠ s in ends c, 1 ≤ ‖log s‖ :=
  (eventually_ends_le_im c 3).mono fun _ ↦ one_le_norm_log

private lemma norm_log_sub_log_le {s w : ℂ} (hs : s ≠ 0) (hw : w ≠ 0) {K : ℝ}
    (h1 : ‖s‖ ≤ K * ‖w‖) (h2 : ‖w‖ ≤ K * ‖s‖) :
    ‖log w - log s‖ ≤ Real.log K + 2 * Real.pi := by
  have hs' := norm_pos_iff.mpr hs
  have hw' := norm_pos_iff.mpr hw
  have hK : 0 < K := pos_of_mul_pos_left (hs'.trans_le h1) hw'.le
  have h3 := Real.log_le_log hs' h1
  have h4 := Real.log_le_log hw' h2
  rw [Real.log_mul hK.ne' (by positivity)] at h3 h4
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [sub_re, log_re, log_re, abs_le]
    constructor <;> linarith
  · rw [sub_im, log_im, log_im]
    exact (abs_arg_sub_arg_lt w s).le

/-- A bound by a power of `log` on a half-plane passes to the derivative on a smaller one. -/
private lemma isBigO_deriv {f : ℂ → ℂ} {c c' : ℝ} (hc : c' < c) (k : ℕ)
    (hf : ∀ᶠ s in ends c', DifferentiableAt ℂ f s) (hO : f =O[ends c'] fun s ↦ log s ^ k) :
    deriv f =O[ends c] fun s ↦ log s ^ k := by
  obtain ⟨C, hC0, hC⟩ := hO.exists_nonneg
  obtain ⟨τ, hτ⟩ := eventually_ends.mp (hf.and hC.bound)
  set δ : ℝ := min (c - c') 1
  have hδ : 0 < δ := lt_min (sub_pos.mpr hc) one_pos
  refine IsBigO.of_bound (C * 9 ^ k / δ) (eventually_ends.mpr ⟨max (τ + 1) 3, fun s hs hs' ↦ ?_⟩)
  obtain ⟨h1, h2⟩ := max_le_iff.mp hs'
  have hball (w : ℂ) (hw : w ∈ Metric.closedBall s δ) : c' < w.re ∧ τ ≤ |w.im| := by
    rw [mem_closedBall_iff_norm] at hw
    have h3 := (abs_le.mp ((abs_re_le_norm (w - s)).trans (hw.trans (min_le_left _ _)))).1
    have h4 := (abs_im_le_norm (w - s)).trans (hw.trans (min_le_right _ _))
    rw [sub_re] at h3
    rw [sub_im, abs_sub_comm] at h4
    exact ⟨by linarith, by linarith [abs_sub_abs_le_abs_sub s.im w.im]⟩
  have hdiff : DiffContOnCl ℂ f (Metric.ball s δ) :=
    DifferentiableOn.diffContOnCl fun w hw ↦ by
      rw [closure_ball s hδ.ne'] at hw
      exact (hτ w (hball w hw).1 (hball w hw).2).1.differentiableWithinAt
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (C := C * 9 ^ k * ‖log s ^ k‖) hδ hdiff
    fun w hw ↦ ?_).trans (le_of_eq (by ring))
  obtain ⟨h3, h4⟩ := hball w (Metric.sphere_subset_closedBall hw)
  have h5 : ‖log w‖ ≤ 9 * ‖log s‖ := by
    have hws : ‖w - s‖ ≤ 1 := (mem_sphere_iff_norm.mp hw).trans_le (min_le_right _ _)
    have hs3 := h2.trans (abs_im_le_norm s)
    have h6 := norm_sub_norm_le w s
    have h7 := norm_sub_norm_le s w
    rw [norm_sub_rev] at h7
    have h8 := norm_log_sub_log_le (s := s) (w := w) (norm_pos_iff.mp (by linarith))
      (norm_pos_iff.mp (by linarith)) (K := 2) (by linarith) (by linarith)
    linarith [norm_sub_norm_le (log w) (log s), one_le_norm_log h2, Real.log_two_lt_d9,
      Real.pi_lt_d2]
  refine (hτ w h3 h4).2.trans ?_
  rw [mul_assoc, norm_pow, norm_pow, ← mul_pow]
  gcongr

/-- If `G' / G = d log s + O(1)`, then the `k`-th derivative of `G` divided by `G` is
`(d log s) ^ k + O(|log s| ^ (k - 1))`. -/
private lemma isBigO_iteratedDeriv_div {G : ℂ → ℂ} {d : ℂ}
    (hG : ∀ c, 1 < c → ∀ᶠ s in ends c, AnalyticAt ℂ G s ∧ G s ≠ 0)
    (hL : ∀ c, 1 < c → (fun s ↦ logDeriv G s - d * log s) =O[ends c] (1 : ℂ → ℂ)) (k : ℕ) :
    ∀ c, 1 < c → (fun s ↦ (iteratedDeriv k G s / G s - (d * log s) ^ k) * log s) =O[ends c]
      fun s ↦ log s ^ k := by
  have hdG (k : ℕ) {s : ℂ} (hs : AnalyticAt ℂ G s) : DifferentiableAt ℂ (iteratedDeriv k G) s := by
    rw [iteratedDeriv_eq_iterate]
    exact (hs.iterated_deriv k).differentiableAt
  induction k with
  | zero =>
    intro c hc
    refine IsBigO.of_bound 0 ?_
    filter_upwards [hG c hc] with s hs
    simp [hs.2]
  | succ k ih =>
    intro c hc
    -- the quotient itself is `O(log ^ k)`
    have hP (c' : ℝ) (hc' : 1 < c') :
        (fun s ↦ iteratedDeriv k G s / G s) =O[ends c'] fun s ↦ log s ^ k := by
      have h1 : (fun s ↦ iteratedDeriv k G s / G s - (d * log s) ^ k) =O[ends c']
          fun s ↦ log s ^ k := by
        refine IsBigO.trans (IsBigO.of_bound 1 ?_) (ih c' hc')
        filter_upwards [eventually_one_le_norm_log c'] with s hs
        rw [one_mul, norm_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) hs
      have h2 : (fun s ↦ (d * log s) ^ k) =O[ends c'] fun s ↦ log s ^ k := by
        simp only [mul_pow]
        exact (isBigO_refl _ _).const_mul_left _
      exact (h1.add h2).congr_left fun s ↦ by ring
    have hc' : 1 < (1 + c) / 2 := by linarith
    have hdiff : ∀ᶠ s in ends ((1 + c) / 2),
        DifferentiableAt ℂ (fun s ↦ iteratedDeriv k G s / G s) s := by
      filter_upwards [hG _ hc'] with s hs
      exact (hdG k hs.1).fun_div hs.1.differentiableAt hs.2
    have hD := isBigO_deriv (by linarith : (1 + c) / 2 < c) k hdiff (hP _ hc')
    have hsum : (fun s ↦ deriv (fun s ↦ iteratedDeriv k G s / G s) s +
        d * ((iteratedDeriv k G s / G s - (d * log s) ^ k) * log s) +
        iteratedDeriv k G s / G s * (logDeriv G s - d * log s)) =O[ends c]
          fun s ↦ log s ^ k := by
      refine (hD.add ((ih c hc).const_mul_left d)).add ?_
      simpa using (hP c hc).mul (hL c hc)
    refine ((hsum.mul (isBigO_refl log (ends c))).congr' ?_ ?_)
    · filter_upwards [hG c hc] with s hs
      rw [deriv_fun_div (hdG k hs.1) hs.1.differentiableAt hs.2, logDeriv_apply, iteratedDeriv_succ]
      have := hs.2
      field_simp
      ring
    · exact Eventually.of_forall fun s ↦ (pow_succ _ _).symm

/-! ### Bounds for the digamma function and the cotangent -/

/-- The digamma function differs from the logarithm by at most `1` for `Re z ≥ 2`. -/
private lemma norm_digamma_sub_log_le {z : ℂ} (hz : 2 ≤ z.re) : ‖digamma z - log z‖ ≤ 1 := by
  have hre (N : ℕ) : (N : ℝ) + 2 ≤ (z + N).re := by simp; linarith
  have hpos (N : ℕ) : 0 < (z + N).re := by linarith [hre N, N.cast_nonneg (α := ℝ)]
  have hz0 (N : ℕ) : z + N ≠ 0 := fun h ↦ by simpa [h] using hpos N
  have hbound (N : ℕ) : ‖log (z + N) - log z - ∑ j ∈ Finset.range N, (z + j)⁻¹‖ ≤
      1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      set u : ℂ := (z + N)⁻¹ with hu
      have hu1 : ‖u‖ ≤ 1 / ((N : ℝ) + 2) := by
        rw [hu, norm_inv, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) ((hre N).trans (re_le_norm _))
      have hu2 : 1 / ((N : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
      have hu3 : 0 < (1 + u).re := by
        rw [add_re, one_re]
        linarith [(abs_le.mp ((abs_re_le_norm u).trans hu1)).1]
      have hlog : log (z + (N + 1 : ℕ)) = log (z + N) + log (1 + u) := by
        have h1 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (hpos N)))
        have h2 := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hu3))
        rw [← log_mul (hz0 N) (fun h ↦ by simp [h] at hu3)
          ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩, mul_add, mul_one, hu,
          mul_inv_cancel₀ (hz0 N), Nat.cast_succ, add_assoc]
      have hstep : ‖log (1 + u) - u‖ ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by
        have h0 : 0 < 1 - ‖u‖ := by linarith
        have h1 : (1 - ‖u‖)⁻¹ ≤ 2 := (inv_le_comm₀ h0 two_pos).mpr (by linarith)
        have h2 := (inv_pos.mpr h0).le
        calc ‖log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 :=
              norm_log_one_add_sub_self_le (by linarith)
          _ ≤ (1 / ((N : ℝ) + 2)) ^ 2 * 2 / 2 := by gcongr
          _ ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
              rw [mul_div_cancel_right₀ _ two_ne_zero, one_div_pow, sq]
              gcongr
              linarith
          _ = 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by field_simp; ring
      rw [hlog, Finset.sum_range_succ, show log (z + N) + log (1 + u) - log z -
        (∑ j ∈ Finset.range N, (z + j)⁻¹ + (z + N)⁻¹) = (log (z + N) - log z -
          ∑ j ∈ Finset.range N, (z + j)⁻¹) + (log (1 + u) - u) by rw [hu]; ring]
      refine (norm_add_le _ _).trans ((add_le_add ih hstep).trans (le_of_eq ?_))
      push_cast
      ring
  have h1 : Tendsto (fun N : ℕ ↦ log (z + N) - Real.log N) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ log (1 + z / N)) atTop (𝓝 (log (1 + 0))) :=
      (continuousAt_clog (by simp)).tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat z))
    rw [add_zero, log_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h2 : z + N = ((N : ℝ) : ℂ) * (1 + z / N) := by
      rw [ofReal_natCast, mul_add, mul_one, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'),
        add_comm]
    rw [h2, log_ofReal_mul (by exact_mod_cast hN) (right_ne_zero_of_mul (h2 ▸ hz0 N)),
      add_sub_cancel_left]
  have h2 := (Complex.hasSum_digamma_series z (by linarith)).tendsto_sum_nat
  have h3 := (continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
  have h4 := ((h2.sub h3).sub_const (log z)).add h1
  rw [add_sub_cancel_right, add_zero] at h4
  refine le_of_tendsto h4.norm (Eventually.of_forall fun N ↦ ?_)
  refine le_trans (le_of_eq (congrArg _ ?_)) ((hbound N).trans
    (sub_le_self _ (by positivity)))
  simp [digammaSeriesTerm, harmonic, add_comm z]
  ring

/-- `ψ(l s + m) = log s + O(1)` for `Re s > c ≥ 0`, as `|Im s| → ∞`. -/
private lemma isBigO_digamma_sub_log {l : ℝ} (hl : 0 < l) (m : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    (fun s : ℂ ↦ digamma (l * s + m) - log s) =O[ends c] (1 : ℂ → ℂ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 - m.re)
  refine IsBigO.of_bound (1 + n + (Real.log (2 / l + 2 * l) + 2 * Real.pi)) ?_
  filter_upwards [eventually_ends_lt_re c, eventually_ends_le_im c ((1 + |m.im|) / l),
    eventually_ends_le_im c (2 * ‖m + n‖ / l), eventually_ends_le_im c 1] with s hs h1 h2 h3
  have hs0 : 0 < ‖s‖ := by linarith [abs_im_le_norm s]
  have hne (k : ℕ) : 1 ≤ ‖l * s + m + k‖ := by
    rw [div_le_iff₀' hl, ← abs_of_pos hl, ← abs_mul] at h1
    have h4 := abs_sub_abs_le_abs_sub (l * s.im) (-m.im)
    rw [abs_neg, sub_neg_eq_add] at h4
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [add_im, im_ofReal_mul, natCast_im, add_zero]
    linarith
  set w : ℂ := l * s + m + n with hw
  -- shift to the half-plane `Re z ≥ 2`
  have hdig : ‖digamma w - log w‖ ≤ 1 := norm_digamma_sub_log_le (by
    simp only [hw, add_re, re_ofReal_mul, natCast_re]
    linarith [mul_nonneg hl.le (hc.trans hs.le)])
  have hsum : ‖∑ k ∈ Finset.range n, (l * s + m + k : ℂ)⁻¹‖ ≤ n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ ?_).trans (by simp))
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hne k)
  have hlog : ‖log w - log s‖ ≤ Real.log (2 / l + 2 * l) + 2 * Real.pi := by
    have h4 : ‖w - l * s‖ ≤ l * ‖s‖ / 2 := by
      rw [show w - l * s = m + n by rw [hw]; ring]
      have := (div_le_iff₀' hl).mp (h2.trans (abs_im_le_norm s))
      linarith
    have h5 : ‖(l * s : ℂ)‖ = l * ‖s‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    have h6 := norm_sub_norm_le w (l * s : ℂ)
    have h7 := norm_sub_norm_le (l * s : ℂ) w
    rw [norm_sub_rev] at h7
    refine norm_log_sub_log_le (norm_pos_iff.mp hs0) (norm_pos_iff.mp ?_) ?_ ?_
    · linarith [hne n]
    · calc ‖s‖ = 2 / l * (l * ‖s‖ / 2) := by field_simp
        _ ≤ 2 / l * ‖w‖ := by gcongr; linarith
        _ ≤ (2 / l + 2 * l) * ‖w‖ := by gcongr; linarith
    · have : 0 ≤ 2 / l * ‖s‖ := by positivity
      linarith
  have hpole (k : ℕ) : (l * s + m : ℂ) ≠ -k := fun h ↦ by
    have := hne k
    rw [h, neg_add_cancel, norm_zero] at this
    linarith
  rw [show digamma (l * s + m) - log s = (digamma w - log w) -
    ∑ k ∈ Finset.range n, (l * s + m + k : ℂ)⁻¹ + (log w - log s) by
      rw [hw, digamma_apply_add_nat hpole]; ring, Pi.one_apply, norm_one, mul_one]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hdig hsum)) hlog)

private lemma norm_cot_pi_mul_le {z : ℂ} (hz : 1 ≤ |z.im|) : ‖cot (Real.pi * z)‖ ≤ 4 := by
  have h1 := PeriodicEntire.norm_sin_pi_lower_bound z hz
  have h2 : ‖cos (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    have h (w : ℂ) (hw : |w.re| = Real.pi * |z.im|) :
        ‖exp w‖ ≤ Real.exp (Real.pi * |z.im|) := by
      rw [norm_exp, ← hw]
      exact Real.exp_le_exp.mpr (le_abs_self _)
    rw [cos, norm_div, norm_ofNat, div_le_iff₀ two_pos, mul_two]
    refine (norm_add_le _ _).trans (add_le_add (h _ ?_) (h _ ?_)) <;> simp [abs_mul]
  have h3 : 0 < ‖sin (Real.pi * z)‖ := lt_of_lt_of_le (by positivity) h1
  rw [cot_eq_cos_div_sin, norm_div, div_le_iff₀ h3]
  linarith

/-! ### The Euler product on `Re s > 1` -/

private lemma abscissa_coeff_le (F : SelbergClassFunction) :
    LSeries.abscissaOfAbsConv F.coeff ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    (F.lseries y (by simpa using hy)).1

private lemma toFun_eventuallyEq (F : SelbergClassFunction) {s : ℂ} (hs : 1 < s.re) :
    F.toFun =ᶠ[𝓝 s] LSeries F.coeff := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with w hw
  exact (F.lseries w hw).2.symm

private lemma differentiableAt_toFun_of_one_lt_re (F : SelbergClassFunction) {s : ℂ}
    (hs : 1 < s.re) : DifferentiableAt ℂ F.toFun s :=
  (LSeries_hasDerivAt ((abscissa_coeff_le F).trans_lt
    (by exact_mod_cast hs))).differentiableAt.congr_of_eventuallyEq (toFun_eventuallyEq F hs)

/-- The Dirichlet convolution identity for the coefficients of `F' = (log F)' F`. -/
private lemma log_mul_coeff (F : SelbergClassFunction) {b : ℕ → ℂ} {σ₀ : ℝ}
    (hb : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable b s ∧ F.toFun s = exp (LSeries b s)) {n : ℕ}
    (hn : n ≠ 0) :
    log n * F.coeff n = ∑ p ∈ n.divisorsAntidiagonal, log p.1 * b p.1 * F.coeff p.2 := by
  have hab : LSeries.abscissaOfAbsConv b ≤ σ₀ :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      (hb y (by simpa using hy)).1
  have haF := abscissa_coeff_le F
  have key : (fun x : ℝ ↦ LSeries (LSeries.logMul F.coeff) x) =ᶠ[atTop]
      fun x : ℝ ↦ LSeries (LSeries.convolution (LSeries.logMul b) F.coeff) x := by
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop σ₀] with x h1 h2
    have h1' : (1 : ℝ) < (x : ℂ).re := by simpa using h1
    have h2' : σ₀ < (x : ℂ).re := by simpa using h2
    have hbx : LSeries.abscissaOfAbsConv b < (x : ℂ).re := hab.trans_lt (by exact_mod_cast h2')
    have d1 := (LSeries_hasDerivAt (haF.trans_lt (by exact_mod_cast h1'))).congr_of_eventuallyEq
      (toFun_eventuallyEq F h1')
    have d2 : HasDerivAt F.toFun (exp (LSeries b x) * -LSeries (LSeries.logMul b) x) x := by
      refine (LSeries_hasDerivAt hbx).cexp.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2'] with w hw
      exact (hb w hw).2
    have d3 := d1.unique d2
    rw [LSeries_convolution' (LSeriesSummable_logMul_of_lt_re hbx) (F.lseries x h1').1,
      (F.lseries x h1').2, (hb x h2').2]
    linear_combination -d3
  have h := LSeries.eq_of_LSeries_eventually_eq
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact haF.trans_lt (EReal.coe_lt_top _))
    ((LSeries.abscissaOfAbsConv_convolution_le _ _).trans_lt (max_lt
      (by rw [LSeries.abscissaOfAbsConv_logMul]; exact hab.trans_lt (EReal.coe_lt_top _))
      (haF.trans_lt (EReal.coe_lt_top _)))) key hn
  simpa [LSeries.logMul, LSeries.convolution_def] using h

private lemma log_natCast_ne_zero {n : ℕ} (hn : 1 < n) : log (n : ℂ) ≠ 0 := by
  rw [← natCast_log]
  exact ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hn)).ne'

private lemma eulerCoeff_prime (F : SelbergClassFunction) {b : ℕ → ℂ} {σ₀ : ℝ}
    (hb : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable b s ∧ F.toFun s = exp (LSeries b s)) {p : ℕ}
    (hp : p.Prime) : b p = F.coeff p := by
  have h := log_mul_coeff F hb hp.ne_zero
  rw [Nat.sum_divisorsAntidiagonal (fun i j ↦ log i * b i * F.coeff j), hp.divisors,
    Finset.sum_pair hp.one_lt.ne] at h
  simp only [Nat.cast_one, log_one, zero_mul, zero_add, Nat.div_self hp.pos, F.coeff_one,
    mul_one] at h
  exact (mul_left_cancel₀ (log_natCast_ne_zero hp.one_lt) h).symm

private lemma eulerCoeff_eq_zero (F : SelbergClassFunction) {b : ℕ → ℂ} {σ₀ : ℝ}
    (hb : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable b s ∧ F.toFun s = exp (LSeries b s)) {n : ℕ}
    (hn : 1 < n) (h0 : ∀ d, d ∣ n → d ≠ 1 → F.coeff d = 0) : b n = 0 := by
  have h := log_mul_coeff F hb (by omega : n ≠ 0)
  rw [h0 n dvd_rfl hn.ne', mul_zero, Finset.sum_eq_single (n, 1)] at h
  · simpa [F.coeff_one, log_natCast_ne_zero hn] using h.symm
  · rintro ⟨d, e⟩ hde hne
    obtain ⟨hde, -⟩ := Nat.mem_divisorsAntidiagonal.mp hde
    dsimp only at hde ⊢
    rw [h0 e ⟨d, by rw [← hde, mul_comm]⟩ fun he ↦ hne ?_, mul_zero]
    rw [he, mul_one] at hde
    rw [hde, he]
  · intro hmem
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, by omega⟩) hmem

private lemma norm_term_prime_pow_le {b : ℕ → ℂ} {θ C : ℝ}
    (hC : ∀ n : ℕ, ‖b n‖ ≤ C * (n : ℝ) ^ θ) (σ : ℝ) (p : Nat.Primes) (k : ℕ) :
    ‖LSeries.term b σ ((p : ℕ) ^ (k + 1))‖ ≤ C * ((p : ℝ) ^ (θ - σ)) ^ (k + 1) := by
  have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.pos
  have hpow : (0 : ℝ) < (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) := by push_cast; positivity
  rw [LSeries.norm_term_eq, ite_eq_right (pow_ne_zero _ p.prop.ne_zero), ofReal_re,
    div_le_iff₀ (Real.rpow_pos_of_pos hpow _)]
  refine (hC _).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.rpow_natCast ((p : ℝ) ^ (θ - σ)), ← Real.rpow_mul hp.le]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  congr 2
  push_cast
  ring

/-- A series over prime powers converges once the sums over the powers of each prime do. -/
private lemma summable_of_primePow {b : ℕ → ℂ} (hb : ∀ n, b n ≠ 0 → IsPrimePow n) {θ C : ℝ}
    (hC : ∀ n : ℕ, ‖b n‖ ≤ C * (n : ℝ) ^ θ) {σ : ℝ} (hσ : θ < σ)
    (h : Summable fun p : Nat.Primes ↦ ∑' k : ℕ, ‖LSeries.term b σ ((p : ℕ) ^ (k + 1))‖) :
    LSeriesSummable b σ := by
  refine Summable.of_norm ?_
  refine ((Subtype.val_injective (p := fun n : ℕ ↦ IsPrimePow n)).summable_iff fun n hn ↦ ?_).mp
    (Nat.Primes.prodNatEquiv.summable_iff.mp ?_)
  · have : b n = 0 := by
      by_contra h0
      exact hn ⟨⟨n, hb n h0⟩, rfl⟩
    rw [LSeries.norm_term_eq, this, norm_zero, zero_div, ite_self]
  · refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun p ↦ ?_, h⟩
    have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_term_prime_pow_le hC σ p k) (Summable.mul_left _ ?_)
    exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)))

/-- The series of the logarithm of `F` converges absolutely for `Re s > 1`. -/
private lemma summable_eulerCoeff (F : SelbergClassFunction) {b : ℕ → ℂ} {σ₀ : ℝ}
    (hb : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable b s ∧ F.toFun s = exp (LSeries b s))
    (hpp : ∀ n, b n ≠ 0 → IsPrimePow n) {θ C : ℝ} (hθ : θ < 1 / 2)
    (hC : ∀ n : ℕ, ‖b n‖ ≤ C * (n : ℝ) ^ θ) {σ : ℝ} (hσ : 1 < σ) : LSeriesSummable b σ := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1)
  refine summable_of_primePow hpp hC (by linarith) ?_
  have h1 : Summable fun p : Nat.Primes ↦ ‖LSeries.term F.coeff σ p‖ :=
    (F.lseries σ (by simpa using hσ)).1.norm.comp_injective Nat.Primes.coe_nat_injective
  have h2 : Summable fun p : Nat.Primes ↦ (p : ℝ) ^ (2 * (θ - σ)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  set q₀ : ℝ := (2 : ℝ) ^ (θ - σ) with hq₀
  have hq₀1 : q₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (h1.add (h2.mul_left (C * (1 - q₀)⁻¹)))
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  set q : ℝ := (p : ℝ) ^ (θ - σ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hqq₀ : q ≤ q₀ := Real.rpow_le_rpow_of_nonpos two_pos hp2 (by linarith)
  have hgeo : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq0.le (by linarith)
  have hle (k : ℕ) := norm_term_prime_pow_le hC σ p k
  have hsum : Summable fun k : ℕ ↦ ‖LSeries.term b σ ((p : ℕ) ^ (k + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      (((summable_nat_add_iff 1).mpr hgeo).mul_left C)
  rw [hsum.tsum_eq_zero_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [zero_add, pow_one, LSeries.norm_term_eq, LSeries.norm_term_eq,
      eulerCoeff_prime F hb p.prop]
  · have hq2 : (p : ℝ) ^ (2 * (θ - σ)) = q ^ 2 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
      norm_num
    calc ∑' k : ℕ, ‖LSeries.term b σ ((p : ℕ) ^ (k + 1 + 1))‖
        ≤ ∑' k : ℕ, C * q ^ 2 * q ^ k :=
          ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum
            (fun k ↦ (hle (k + 1)).trans (le_of_eq (by ring))) (hgeo.mul_left _)
      _ = C * q ^ 2 * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le (by linarith)]
      _ ≤ C * q ^ 2 * (1 - q₀)⁻¹ := by
          have : (1 - q)⁻¹ ≤ (1 - q₀)⁻¹ := inv_anti₀ (by linarith) (by linarith)
          gcongr
      _ = C * (1 - q₀)⁻¹ * (p : ℝ) ^ (2 * (θ - σ)) := by rw [hq2]; ring

/-- Analytic continuation of an identity `f = exp (∑ b(n) n ^ (-s))` to a larger half-plane. -/
private lemma eq_exp_lseries {f : ℂ → ℂ} {b : ℕ → ℂ} {σ₀ σ₁ : ℝ}
    (hf : ∀ s : ℂ, σ₁ < s.re → DifferentiableAt ℂ f s)
    (hb : ∀ σ : ℝ, σ₁ < σ → LSeriesSummable b σ)
    (h : ∀ s : ℂ, σ₀ < s.re → f s = exp (LSeries b s)) {s : ℂ} (hs : σ₁ < s.re) :
    f s = exp (LSeries b s) := by
  have hopen (σ : ℝ) : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
  have hab := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hb
  have h1 : AnalyticOnNhd ℂ f {s | σ₁ < s.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ (hf w hw).differentiableWithinAt) (hopen σ₁)
  have h2 : AnalyticOnNhd ℂ (fun s ↦ exp (LSeries b s)) {s | σ₁ < s.re} := fun w hw ↦
    (LSeries_analyticOnNhd b w (hab.trans_lt (by exact_mod_cast hw))).cexp
  have hz : (max σ₀ σ₁ : ℝ) < ((max σ₀ σ₁ + 1 : ℝ) : ℂ).re := by simp
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2
    (convex_halfSpace_re_gt (r := σ₁)).isPreconnected ((le_max_right _ _).trans_lt hz) ?_ hs
  filter_upwards [(hopen σ₀).mem_nhds ((le_max_left _ _).trans_lt hz)] with w hw using h w hw

/-- `F` is the exponential of an absolutely convergent Dirichlet series for `Re s > 1`. -/
private lemma exists_eq_exp_lseries (F : SelbergClassFunction) :
    ∃ b : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F.toFun s = exp (LSeries b s) := by
  obtain ⟨b, hpp, ⟨θ, hθ, C, hC⟩, σ₀, hb⟩ := F.eulerProduct
  have hsum (σ : ℝ) (hσ : 1 < σ) := summable_eulerCoeff F hb hpp hθ hC hσ
  refine ⟨b, fun s hs ↦ ⟨(hsum s.re hs).of_re_le_re (by simp), ?_⟩⟩
  exact eq_exp_lseries (fun w ↦ differentiableAt_toFun_of_one_lt_re F) hsum
    (fun w hw ↦ (hb w hw).2) hs

private lemma toFun_ne_zero (F : SelbergClassFunction) {s : ℂ} (hs : 1 < s.re) :
    F.toFun s ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_eq_exp_lseries F
  rw [(hb s hs).2]
  exact exp_ne_zero _

private lemma isBigO_logDeriv_toFun (F : SelbergClassFunction) {c : ℝ} (hc : 1 < c) :
    logDeriv F.toFun =O[ends c] (1 : ℂ → ℂ) := by
  obtain ⟨b, hb⟩ := exists_eq_exp_lseries F
  have hab : LSeries.abscissaOfAbsConv b ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      (hb y (by simpa using hy)).1
  have hsum : LSeriesSummable (LSeries.logMul b) c :=
    LSeriesSummable_logMul_of_lt_re (hab.trans_lt (by simpa using EReal.coe_lt_coe_iff.mpr hc))
  refine IsBigO.of_bound (∑' n, ‖LSeries.term (LSeries.logMul b) c n‖) ?_
  filter_upwards [eventually_ends_lt_re c] with s hs
  have hev : F.toFun =ᶠ[𝓝 s] fun w ↦ exp (LSeries b w) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (hc.trans hs)] with w hw
    exact (hb w hw).2
  have hd := (LSeries_hasDerivAt (hab.trans_lt (by exact_mod_cast hc.trans hs) :
    LSeries.abscissaOfAbsConv b < s.re)).cexp
  rw [(logDeriv_congr_nhds hev).self_of_nhds, logDeriv_apply, hd.deriv,
    mul_div_cancel_left₀ _ (exp_ne_zero _), norm_neg, Pi.one_apply, norm_one, mul_one]
  exact tsum_of_norm_bounded hsum.norm.hasSum
    (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs.le))

/-! ### The reflected function -/

private lemma Q_ne_zero (F : SelbergClassFunction) : (F.Q : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr F.Q_pos.ne'

private lemma omega_ne_zero (F : SelbergClassFunction) : F.omega ≠ 0 :=
  norm_pos_iff.mp (F.norm_omega ▸ one_pos)

/-- The reflected function `w ↦ conj (f (1 - conj w))`. -/
private noncomputable def reflected (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (starRingEnd ℂ) (f (1 - (starRingEnd ℂ) w))

private lemma functionalEquation_reflected (F : SelbergClassFunction) {s : ℂ} (h0 : s ≠ 0)
    (h1 : s ≠ 1) (h2 : ∀ j (n : ℕ), (F.lam j : ℂ) * s + F.mu j ≠ -n)
    (h3 : ∀ j (n : ℕ), (F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j) ≠ -n) :
    F.omega * (reflected F.toFun s * ((F.Q : ℂ) ^ (1 - s) *
      ∏ j, Gamma ((F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j)))) =
      F.toFun s * ((F.Q : ℂ) ^ s * ∏ j, Gamma ((F.lam j : ℂ) * s + F.mu j)) := by
  have h := F.functionalEquation s h0 h1 fun j n ↦ ⟨h2 j n, fun h ↦ h3 j n ?_⟩
  · have hQ : (starRingEnd ℂ) ((F.Q : ℂ) ^ (1 - (starRingEnd ℂ) s)) = (F.Q : ℂ) ^ (1 - s) := by
      have := cpow_conj (F.Q : ℂ) (1 - (starRingEnd ℂ) s) (by
        rw [arg_ofReal_of_nonneg F.Q_pos.le]
        exact Real.pi_pos.ne)
      rw [conj_ofReal] at this
      rw [← this]
      simp
    rw [map_mul, map_mul, hQ, map_prod] at h
    simp only [← Gamma_conj, map_add, map_mul, map_sub, map_one, conj_ofReal, conj_conj] at h
    rw [reflected, ← mul_assoc (F.toFun s), h]
    ring
  · simpa using congrArg (starRingEnd ℂ) h

/-- Points at which all the arguments of the Gamma factors have imaginary part of modulus `≥ 1`. -/
private def Far (F : SelbergClassFunction) (s : ℂ) : Prop :=
  s.im ≠ 0 ∧ ∀ j, 1 ≤ |F.lam j * s.im + (F.mu j).im|

private lemma eventually_far (F : SelbergClassFunction) (c : ℝ) : ∀ᶠ s in ends c, Far F s := by
  refine .and ?_ (eventually_all.mpr fun j ↦ ?_)
  · filter_upwards [eventually_ends_le_im c 1] with s hs h
    rw [h, abs_zero] at hs
    linarith
  · filter_upwards [eventually_ends_le_im c ((1 + |(F.mu j).im|) / F.lam j)] with s hs
    rw [div_le_iff₀ (F.lam_pos j)] at hs
    have h1 := abs_sub_abs_le_abs_sub (F.lam j * s.im) (-(F.mu j).im)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (F.lam_pos j)] at h1
    linarith

private lemma ne_neg_natCast_of_im {z : ℂ} (hz : 1 ≤ |z.im|) (n : ℕ) : z ≠ -n := fun h ↦ by
  rw [h] at hz
  norm_num at hz

private lemma ne_intCast_of_im {z : ℂ} (hz : 1 ≤ |z.im|) (n : ℤ) : z ≠ n := fun h ↦ by
  rw [h] at hz
  norm_num at hz

private lemma Far.im_arg {F : SelbergClassFunction} {s : ℂ} (hs : Far F s) (j : Fin F.r) :
    1 ≤ |((F.lam j : ℂ) * s + F.mu j).im| := by
  simpa using hs.2 j

private lemma Far.im_arg_reflected {F : SelbergClassFunction} {s : ℂ} (hs : Far F s)
    (j : Fin F.r) : 1 ≤ |((F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j)).im| := by
  have h : ((F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j)).im =
      -(F.lam j * s.im + (F.mu j).im) := by
    simp
    ring
  rw [h, abs_neg]
  exact hs.2 j

private lemma Far.functionalEquation {F : SelbergClassFunction} {s : ℂ} (hs : Far F s) :
    F.omega * (reflected F.toFun s * ((F.Q : ℂ) ^ (1 - s) *
      ∏ j, Gamma ((F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j)))) =
      F.toFun s * ((F.Q : ℂ) ^ s * ∏ j, Gamma ((F.lam j : ℂ) * s + F.mu j)) :=
  functionalEquation_reflected F (fun h ↦ hs.1 (by simp [h])) (fun h ↦ hs.1 (by simp [h]))
    (fun j ↦ ne_neg_natCast_of_im (hs.im_arg j))
    fun j ↦ ne_neg_natCast_of_im (hs.im_arg_reflected j)

private lemma logDeriv_gammaFactor {r : ℕ} {q : ℂ} (hq : q ≠ 0) {e : ℂ → ℂ}
    {g : Fin r → ℂ → ℂ} {e' : ℂ} {g' : Fin r → ℂ} {s : ℂ} (he : HasDerivAt e e' s)
    (hg : ∀ j, HasDerivAt (g j) (g' j) s) (h : ∀ j (n : ℕ), g j s ≠ -n) :
    q ^ e s * ∏ j, Gamma (g j s) ≠ 0 ∧
      DifferentiableAt ℂ (fun w ↦ q ^ e w * ∏ j, Gamma (g j w)) s ∧
      logDeriv (fun w ↦ q ^ e w * ∏ j, Gamma (g j w)) s =
        e' * log q + ∑ j, g' j * digamma (g j s) := by
  have h1 : q ^ e s ≠ 0 := by simp [cpow_eq_zero_iff, hq]
  have h2 (j : Fin r) : Gamma (g j s) ≠ 0 := Gamma_ne_zero (h j)
  have h3 (j : Fin r) : DifferentiableAt ℂ (fun w ↦ Gamma (g j w)) s :=
    (differentiableAt_Gamma _ (h j)).comp s (hg j).differentiableAt
  have h4 := he.const_cpow (.inl hq)
  have h5 : DifferentiableAt ℂ (fun w ↦ ∏ j, Gamma (g j w)) s := by fun_prop
  have h6 : ∏ j, Gamma (g j s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ h2 j
  refine ⟨mul_ne_zero h1 h6, h4.differentiableAt.mul h5, ?_⟩
  rw [logDeriv_fun_mul s h1 h6 h4.differentiableAt h5]
  congr 1
  · rw [logDeriv_apply, h4.deriv]
    field_simp
  · rw [logDeriv_fun_prod (fun j _ ↦ h2 j) fun j _ ↦ h3 j]
    exact Finset.sum_congr rfl fun j _ ↦ (hg j).logDeriv_Gamma (h j)

private lemma logDeriv_reflected (F : SelbergClassFunction) {s : ℂ} (hs : ∀ᶠ w in 𝓝 s, Far F w)
    (hre : 1 < s.re) : DifferentiableAt ℂ (reflected F.toFun) s ∧ reflected F.toFun s ≠ 0 ∧
    logDeriv (reflected F.toFun) s = logDeriv F.toFun s + 2 * log F.Q + ∑ j, F.lam j *
      (digamma (F.lam j * s + F.mu j) +
        digamma (F.lam j * (1 - s) + (starRingEnd ℂ) (F.mu j))) := by
  have hF := hs.self_of_nhds
  have hQ := F.Q_ne_zero
  have hid := hasDerivAt_id' s
  have hd1 (j : Fin F.r) : HasDerivAt (fun w ↦ (F.lam j : ℂ) * w + F.mu j) (F.lam j) s := by
    simpa using (hid.const_mul (F.lam j : ℂ)).add_const (F.mu j)
  have hd2 (j : Fin F.r) : HasDerivAt
      (fun w ↦ (F.lam j : ℂ) * (1 - w) + (starRingEnd ℂ) (F.mu j)) (-F.lam j) s := by
    simpa using ((hid.const_sub 1).const_mul (F.lam j : ℂ)).add_const ((starRingEnd ℂ) (F.mu j))
  obtain ⟨a1, a2, a3⟩ := logDeriv_gammaFactor hQ hid hd1
    fun j ↦ ne_neg_natCast_of_im (hF.im_arg j)
  obtain ⟨b1, b2, b3⟩ := logDeriv_gammaFactor hQ (hid.const_sub 1) hd2
    fun j ↦ ne_neg_natCast_of_im (hF.im_arg_reflected j)
  have hF0 := toFun_ne_zero F hre
  have hF1 := differentiableAt_toFun_of_one_lt_re F hre
  have hFE := hF.functionalEquation
  have hG0 : reflected F.toFun s ≠ 0 := fun h ↦ by
    rw [h, zero_mul, mul_zero] at hFE
    exact mul_ne_zero hF0 a1 hFE.symm
  have hev : (fun w ↦ F.omega * (reflected F.toFun w * ((F.Q : ℂ) ^ (1 - w) *
      ∏ j, Gamma ((F.lam j : ℂ) * (1 - w) + (starRingEnd ℂ) (F.mu j))))) =ᶠ[𝓝 s]
      fun w ↦ F.toFun w * ((F.Q : ℂ) ^ w * ∏ j, Gamma ((F.lam j : ℂ) * w + F.mu j)) :=
    hs.mono fun w hw ↦ hw.functionalEquation
  have hG : DifferentiableAt ℂ (reflected F.toFun) s := by
    refine ((hF1.mul a2).fun_div (b2.const_mul F.omega) (mul_ne_zero F.omega_ne_zero b1))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hev, (b2.continuousAt.eventually_ne b1)] with w h1 h2
    rw [eq_div_iff (mul_ne_zero F.omega_ne_zero h2), Pi.mul_apply, ← h1]
    ring
  refine ⟨hG, hG0, ?_⟩
  have key := (logDeriv_congr_nhds hev).self_of_nhds
  rw [logDeriv_const_mul _ _ F.omega_ne_zero, logDeriv_fun_mul s hG0 b1 hG b2,
    logDeriv_fun_mul s hF0 a1 hF1 a2, a3, b3] at key
  simp only [mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at key ⊢
  linear_combination key

private lemma isBigO_logDeriv_reflected (F : SelbergClassFunction) {c : ℝ} (hc : 1 < c) :
    (fun s ↦ logDeriv (reflected F.toFun) s - F.degree * log s) =O[ends c] (1 : ℂ → ℂ) := by
  have hcot (j : Fin F.r) : (fun s : ℂ ↦ Real.pi *
      cot (Real.pi * ((F.lam j : ℂ) * s + (1 - F.lam j - (starRingEnd ℂ) (F.mu j))))) =O[ends c]
        (1 : ℂ → ℂ) := by
    refine IsBigO.of_bound (Real.pi * 4) ?_
    filter_upwards [eventually_far F c] with s hs
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Pi.one_apply, norm_one, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_cot_pi_mul_le (by simpa using hs.2 j)) Real.pi_pos.le
  have hsum : (fun s : ℂ ↦ logDeriv F.toFun s + 2 * log F.Q + ∑ j, F.lam j *
      ((digamma (F.lam j * s + F.mu j) - log s) +
        (digamma (F.lam j * s + (1 - F.lam j - (starRingEnd ℂ) (F.mu j))) - log s) +
        Real.pi * cot (Real.pi * (F.lam j * s + (1 - F.lam j - (starRingEnd ℂ) (F.mu j))))))
      =O[ends c] (1 : ℂ → ℂ) := by
    refine ((isBigO_logDeriv_toFun F hc).add ?_).add
      (IsBigO.fun_sum fun j _ ↦ (((isBigO_digamma_sub_log (F.lam_pos j) _ (by linarith)).add
        (isBigO_digamma_sub_log (F.lam_pos j) _ (by linarith))).add (hcot j)).const_mul_left _)
    exact isBigO_const_const _ one_ne_zero _
  refine hsum.congr' ?_ .rfl
  filter_upwards [eventually_ends_lt_re c, eventually_ends_nhds (eventually_far F c)] with s h1 h2
  rw [(logDeriv_reflected F h2 (hc.trans h1)).2.2]
  have hF := h2.self_of_nhds
  have hrefl (j : Fin F.r) : digamma (F.lam j * (1 - s) + (starRingEnd ℂ) (F.mu j)) =
      digamma (F.lam j * s + (1 - F.lam j - (starRingEnd ℂ) (F.mu j))) +
        Real.pi * cot (Real.pi * (F.lam j * s + (1 - F.lam j - (starRingEnd ℂ) (F.mu j)))) := by
    rw [← digamma_one_sub (ne_intCast_of_im (by simpa using hF.2 j))]
    congr 1
    ring
  simp only [hrefl, degree, ofReal_mul, ofReal_ofNat, ofReal_sum, mul_assoc, Finset.sum_mul,
    Finset.mul_sum]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The main term of the theorem is `(d_F log s) ^ k` times the reflected function. -/
private lemma mainTerm_eq (F : SelbergClassFunction) (k : ℕ) {s : ℂ} (hs : Far F s) :
    (F.degree : ℂ) ^ k / ((Real.pi : ℂ) ^ F.r * F.omega) * (F.Q : ℂ) ^ (2 * s - 1) *
      (∏ j, Gamma ((F.lam j : ℂ) * s + F.mu j) *
        Gamma ((F.lam j : ℂ) * s + 1 - F.lam j - (starRingEnd ℂ) (F.mu j))) *
      (∏ j, sin (Real.pi * (-(F.lam j : ℂ) * s + F.lam j + (starRingEnd ℂ) (F.mu j)))) *
      log s ^ k * F.toFun s = (F.degree * log s) ^ k * reflected F.toFun s := by
  have hQ := F.Q_ne_zero
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hQ1 : (F.Q : ℂ) ^ (1 - s) ≠ 0 := by simp [cpow_eq_zero_iff, hQ]
  have hP : ∏ j, Gamma ((F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Gamma_ne_zero (ne_neg_natCast_of_im (hs.im_arg_reflected j))
  have hprod : (∏ j, Gamma ((F.lam j : ℂ) * s + F.mu j) *
        Gamma ((F.lam j : ℂ) * s + 1 - F.lam j - (starRingEnd ℂ) (F.mu j))) *
      (∏ j, sin (Real.pi * (-(F.lam j : ℂ) * s + F.lam j + (starRingEnd ℂ) (F.mu j)))) *
      (∏ j, Gamma ((F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j))) =
      (Real.pi : ℂ) ^ F.r * ∏ j, Gamma ((F.lam j : ℂ) * s + F.mu j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Fin.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    set w : ℂ := (F.lam j : ℂ) * (1 - s) + (starRingEnd ℂ) (F.mu j) with hw
    have h1 : sin (Real.pi * w) ≠ 0 := fun h ↦ by
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h
      exact ne_intCast_of_im (hs.im_arg_reflected j) n
        (mul_left_cancel₀ hπ (hn.trans (mul_comm _ _)))
    have h2 := (eq_div_iff h1).mp (Gamma_mul_Gamma_one_sub w)
    rw [show (F.lam j : ℂ) * s + 1 - F.lam j - (starRingEnd ℂ) (F.mu j) = 1 - w by rw [hw]; ring,
      show -(F.lam j : ℂ) * s + F.lam j + (starRingEnd ℂ) (F.mu j) = w by rw [hw]; ring]
    linear_combination Gamma ((F.lam j : ℂ) * s + F.mu j) * h2
  have hpow : (F.Q : ℂ) ^ (2 * s - 1) * (F.Q : ℂ) ^ (1 - s) = (F.Q : ℂ) ^ s := by
    rw [← cpow_add _ _ hQ]
    ring_nf
  have hFE := hs.functionalEquation
  rw [← hpow] at hFE
  refine mul_right_cancel₀ (mul_ne_zero hQ1 hP) ?_
  simp only [mul_pow, div_mul_eq_mul_div]
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hπ) F.omega_ne_zero)]
  linear_combination (F.degree : ℂ) ^ k * log s ^ k * F.toFun s * (F.Q : ℂ) ^ (2 * s - 1) *
    (F.Q : ℂ) ^ (1 - s) * hprod - (F.degree : ℂ) ^ k * log s ^ k * (Real.pi : ℂ) ^ F.r * hFE

/-! ### Functional equations without Gamma factors -/

private lemma differentiableAt_reflected {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f (1 - (starRingEnd ℂ) w)) : DifferentiableAt ℂ (reflected f) w := by
  have h := (DifferentiableAt.comp (g := f) ((starRingEnd ℂ) w) hf
    ((differentiableAt_const _).sub differentiableAt_id)).conj_conj
  rw [conj_conj] at h
  exact h

/-- If the functional equation of `F` has no Gamma factor, then the restriction of `F` to `s ≠ 1`
extends to an entire function with the same functional equation. -/
private lemma exists_entire (F : SelbergClassFunction) (hr : F.r = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, s ≠ 1 → f s = F.toFun s) ∧
      ∀ s, F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) = f s * (F.Q : ℂ) ^ s := by
  have : IsEmpty (Fin F.r) := by rw [hr]; infer_instance
  have hQ := F.Q_ne_zero
  have hFE (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
      F.omega * (reflected F.toFun s * (F.Q : ℂ) ^ (1 - s)) = F.toFun s * (F.Q : ℂ) ^ s := by
    simpa using functionalEquation_reflected F h0 h1 (fun j ↦ isEmptyElim j)
      (fun j ↦ isEmptyElim j)
  have hω : F.omega * (starRingEnd ℂ) F.omega = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, F.norm_omega]
    norm_num
  set v : ℂ := F.omega * ((starRingEnd ℂ) (F.toFun 0) * (F.Q : ℂ)⁻¹) with hv
  set f : ℂ → ℂ := Function.update F.toFun 1 v with hf
  have hf1 : f 1 = v := Function.update_self ..
  have hfne (s : ℂ) (hs : s ≠ 1) : f s = F.toFun s := Function.update_of_ne hs ..
  have hfe (s : ℂ) : F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) = f s * (F.Q : ℂ) ^ s := by
    rcases eq_or_ne s 0 with rfl | h0
    · rw [reflected, map_zero, sub_zero, hf1, hfne 0 zero_ne_one, cpow_zero, cpow_one, hv, map_mul,
        map_mul, map_inv₀, conj_ofReal, conj_conj]
      field_simp
      linear_combination F.toFun 0 * hω
    rcases eq_or_ne s 1 with rfl | h1
    · rw [reflected, map_one, sub_self, hf1, hfne 0 zero_ne_one, cpow_zero, cpow_one, hv]
      field_simp
    · have h2 : reflected f s = reflected F.toFun s := by
        rw [reflected, reflected, hfne _ fun h ↦ h0 (by simpa using h)]
      rw [h2, hfne s h1]
      exact hFE s h0 h1
  obtain ⟨m, g, hg, -, hgF⟩ := F.analyticContinuation
  have hdiff (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ f s := by
    refine (hg.differentiableAt.fun_div (((differentiableAt_id (x := s)).sub_const 1).pow m)
      (pow_ne_zero _ (sub_ne_zero.mpr hs))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with w hw
    exact (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hw))).mpr
      (by rw [hfne w hw, hgF w hw, mul_comm])
  refine ⟨f, fun s ↦ ?_, hfne, hfe⟩
  rcases eq_or_ne s 1 with rfl | h1
  · have h2 : f = fun s ↦ F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) / (F.Q : ℂ) ^ s :=
      funext fun s ↦ by rw [hfe, mul_div_cancel_right₀ _ (by simp [cpow_eq_zero_iff, hQ])]
    have h3 : DifferentiableAt ℂ (reflected f) 1 :=
      differentiableAt_reflected (hdiff _ (by simp))
    rw [h2]
    refine DifferentiableAt.fun_div ((h3.mul ?_).const_mul _) ?_ (by simp [hQ])
    · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (.inl hQ)
    · exact differentiableAt_id.const_cpow (.inl hQ)
  · exact hdiff s h1

private lemma norm_eq_of_functionalEquation (F : SelbergClassFunction) {f : ℂ → ℂ}
    (hfe : ∀ s, F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) = f s * (F.Q : ℂ) ^ s) (s : ℂ) :
    ‖f s‖ = ‖f (1 - (starRingEnd ℂ) s)‖ * F.Q ^ (1 - 2 * s.re) := by
  have h := congrArg norm (hfe s)
  rw [norm_mul, norm_mul, norm_mul, F.norm_omega, one_mul, reflected, RCLike.norm_conj,
    norm_cpow_eq_rpow_re_of_pos F.Q_pos, norm_cpow_eq_rpow_re_of_pos F.Q_pos, sub_re, one_re] at h
  refine mul_right_cancel₀ (Real.rpow_pos_of_pos F.Q_pos s.re).ne' ?_
  rw [← h, mul_assoc, ← Real.rpow_add F.Q_pos]
  ring_nf

/-- An entire function `f` that equals `F` for `s ≠ 1` and satisfies the functional equation without
Gamma factors is bounded for `Re s ≥ -1`, and `O(Q ^ (1 - 2 Re s))` for `Re s ≤ -1`. -/
private lemma exists_bound_strip (F : SelbergClassFunction) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfF : ∀ s, s ≠ 1 → f s = F.toFun s)
    (hfe : ∀ s, F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) = f s * (F.Q : ℂ) ^ s) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s : ℂ, -1 ≤ s.re → ‖f s‖ ≤ K) ∧
      ∀ s : ℂ, s.re ≤ -1 → ‖f s‖ ≤ K * F.Q ^ (1 - 2 * s.re) := by
  have hQ := F.Q_pos
  have hsum : LSeriesSummable F.coeff 2 := (F.lseries 2 (by norm_num)).1
  set A : ℝ := ∑' n, ‖LSeries.term F.coeff 2 n‖ with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun _ ↦ norm_nonneg _
  have hright (s : ℂ) (hs : 2 ≤ s.re) : ‖f s‖ ≤ A := by
    have hs1 : 1 < s.re := by linarith
    rw [hfF s fun h ↦ by norm_num [h] at hs1, ← (F.lseries s hs1).2]
    exact tsum_of_norm_bounded hsum.norm.hasSum
      (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs))
  have hleft (s : ℂ) (hs : s.re ≤ -1) : ‖f s‖ ≤ A * F.Q ^ (1 - 2 * s.re) := by
    rw [norm_eq_of_functionalEquation F hfe]
    refine mul_le_mul_of_nonneg_right (hright _ ?_) (Real.rpow_nonneg hQ.le _)
    simp
    linarith
  have hstrip (s : ℂ) (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2) : ‖f s‖ ≤ max A (A * F.Q ^ (3 : ℝ)) := by
    refine PhragmenLindelof.vertical_strip hf.diffContOnCl ⟨1, ?_, 1, ?_⟩ (fun z hz ↦ ?_)
      (fun z hz ↦ (hright z hz.ge).trans (le_max_left _ _)) h1 h2
    · rw [lt_div_iff₀ (by norm_num)]
      linarith [Real.pi_gt_three]
    · obtain ⟨m, g, -, ⟨ρ, A₀, hg⟩, hgF⟩ := F.analyticContinuation
      obtain ⟨X, hX⟩ := eventually_atTop.mp
        ((isLittleO_rpow_exp_atTop ρ).bound (Real.exp_pos (-2)))
      refine IsBigO.of_bound |A₀| ?_
      rw [eventually_inf_principal, eventually_comap]
      filter_upwards [eventually_ge_atTop (max 1 X)] with t ht z hzt hz
      have him : max 1 X ≤ |z.im| := ht.trans_eq hzt.symm
      have him1 := (le_max_left 1 X).trans him
      have hz1 : 1 ≤ ‖z - 1‖ := him1.trans (by simpa using abs_im_le_norm (z - 1))
      have hzne : z ≠ 1 := fun h ↦ by norm_num [h] at hz1
      have hzn : ‖z‖ ≤ 2 + |z.im| := (norm_le_abs_re_add_abs_im z).trans
        (add_le_add (abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩) le_rfl)
      have hexp : ‖z‖ ^ ρ ≤ Real.exp |z.im| := by
        have h3 := hX ‖z‖ ((le_max_right 1 X).trans (him.trans (abs_im_le_norm z)))
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          ← Real.exp_add] at h3
        exact h3.trans (Real.exp_le_exp.mpr (by linarith))
      rw [one_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, hfF z hzne]
      calc ‖F.toFun z‖ ≤ ‖z - 1‖ ^ m * ‖F.toFun z‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz1)
        _ = ‖g z‖ := by rw [hgF z hzne, norm_mul, norm_pow]
        _ ≤ A₀ * Real.exp (‖z‖ ^ ρ) := hg z
        _ ≤ |A₀| * Real.exp (Real.exp |z.im|) := by gcongr; exact le_abs_self _
    · refine ((hleft z hz.le).trans (le_of_eq ?_)).trans (le_max_right _ _)
      rw [hz]
      norm_num
  refine ⟨max A (A * F.Q ^ (3 : ℝ)), hA0.trans (le_max_left _ _), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases le_total s.re 2 with h | h
    · exact hstrip s hs h
    · exact (hright s h).trans (le_max_left _ _)
  · exact (hleft s hs).trans (by gcongr; exact le_max_left _ _)

private lemma norm_term_mul_cpow_le (a : ℕ → ℂ) {M : ℝ} (hM : 0 < M) (s : ℂ) {n : ℕ}
    (h : (n : ℝ) ≤ M ∧ s.re ≤ 2 ∨ M ≤ n ∧ 2 ≤ s.re) :
    ‖LSeries.term a s n * (M : ℂ) ^ s‖ ≤ ‖LSeries.term a 2 n‖ * M ^ (2 : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by positivity
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hM, LSeries.norm_term_eq, LSeries.norm_term_eq,
    ite_eq_right hn, ite_eq_right hn, re_ofNat, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_div_assoc, mul_div_assoc, ← Real.div_rpow hM.le hn'.le, ← Real.div_rpow hM.le hn'.le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hn').mpr h1) h2
  · exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hn').mpr h1) h2

/-- If the functional equation of `F` has no Gamma factor, `max 1 (Q ^ 2) ≤ M` and
`N - 1 ≤ M ≤ N`, then the remainder of the Dirichlet series of `F` after the terms `n < N`, times
`M ^ s`, is constant. -/
private lemma remainder_mul_cpow_eq (F : SelbergClassFunction) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hfF : ∀ s, s ≠ 1 → f s = F.toFun s)
    (hfe : ∀ s, F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) = f s * (F.Q : ℂ) ^ s) {N : ℕ}
    {M : ℝ} (hM1 : 1 ≤ M) (hMQ : F.Q ^ (2 : ℝ) ≤ M) (hMN : (N : ℝ) - 1 ≤ M) (hNM : M ≤ N)
    (s w : ℂ) : (f s - ∑ n ∈ Finset.range N, LSeries.term F.coeff s n) * (M : ℂ) ^ s =
      (f w - ∑ n ∈ Finset.range N, LSeries.term F.coeff w n) * (M : ℂ) ^ w := by
  have hQ := F.Q_pos
  have hM0 : 0 < M := by linarith
  obtain ⟨K, hK0, hK1, hK2⟩ := exists_bound_strip F hf hfF hfe
  have hsum := (F.lseries 2 (by norm_num)).1.norm
  set A : ℝ := ∑' n, ‖LSeries.term F.coeff 2 n‖ with hA
  refine Differentiable.apply_eq_apply_of_bounded
    (f := fun s ↦ (f s - ∑ n ∈ Finset.range N, LSeries.term F.coeff s n) * (M : ℂ) ^ s)
    (fun s ↦ (hf.differentiableAt.sub (DifferentiableAt.fun_sum fun n _ ↦
      (LSeries.hasDerivAt_term F.coeff n s).differentiableAt)).mul
      (differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hM0.ne'))))
    (isBounded_iff_forall_norm_le.mpr ⟨K * M ^ (2 : ℝ) + K * F.Q + A * M ^ (2 : ℝ), ?_⟩) s w
  rintro _ ⟨s, rfl⟩
  dsimp only
  rcases le_total 2 s.re with h | h
  · have hs1 : 1 < s.re := by linarith
    obtain ⟨h1, h2⟩ := F.lseries s hs1
    rw [hfF s fun h ↦ by norm_num [h] at hs1, ← h2, LSeries, ← h1.sum_add_tsum_nat_add N,
      add_sub_cancel_left, ← tsum_mul_right]
    refine (tsum_of_norm_bounded (((summable_nat_add_iff N).mpr hsum).hasSum.mul_right _) fun n ↦
      norm_term_mul_cpow_le F.coeff hM0 s (.inr ⟨hNM.trans ?_, h⟩)).trans ?_
    · exact_mod_cast Nat.le_add_left N n
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
      rw [hA, ← hsum.sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · rw [sub_mul, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hM0]
      rcases le_total (-1) s.re with h' | h'
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        exact mul_le_mul (hK1 s h') (Real.rpow_le_rpow_of_exponent_le hM1 h) (by positivity) hK0
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        calc ‖f s‖ * M ^ s.re ≤ K * F.Q ^ (1 - 2 * s.re) * M ^ s.re := by gcongr; exact hK2 s h'
          _ = K * F.Q * (M / F.Q ^ (2 : ℝ)) ^ s.re := by
              rw [Real.div_rpow hM0.le (by positivity), ← Real.rpow_mul hQ.le, Real.rpow_sub hQ,
                Real.rpow_one]
              ring
          _ ≤ K * F.Q := mul_le_of_le_one_right (by positivity)
              (Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div (by positivity)).mpr hMQ)
                (by linarith))
    · refine (norm_sum_le_of_le _ fun n hn ↦ norm_term_mul_cpow_le F.coeff hM0 s
        (.inl ⟨?_, h⟩)).trans ?_
      · have : (n : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hn
        linarith
      · rw [← Finset.sum_mul]
        gcongr
        exact hsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _

/-- If the functional equation of `F` has no Gamma factor, then only finitely many Dirichlet
coefficients of `F` are nonzero. -/
private lemma exists_coeff_eq_zero (F : SelbergClassFunction) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hfF : ∀ s, s ≠ 1 → f s = F.toFun s)
    (hfe : ∀ s, F.omega * (reflected f s * (F.Q : ℂ) ^ (1 - s)) = f s * (F.Q : ℂ) ^ s) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → F.coeff n = 0 := by
  have hpoly (N : ℕ) (h1 : 2 ≤ N) (h2 : F.Q ^ (2 : ℝ) < N) (s : ℂ) :
      f s = ∑ n ∈ Finset.range N, LSeries.term F.coeff s n := by
    have hN : (2 : ℝ) ≤ N := by exact_mod_cast h1
    -- compare the constants for two values of `M`
    set M : ℝ := max (max 1 (F.Q ^ (2 : ℝ))) (N - 1) with hM
    have hMN : M < N := max_lt (max_lt (by linarith) h2) (by linarith)
    have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have e1 (s : ℂ) := remainder_mul_cpow_eq F hf hfF hfe hM1
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) hMN.le s 1
    have e2 := e1 0
    have e3 := remainder_mul_cpow_eq F hf hfF hfe (N := N) (by linarith) h2.le (by linarith)
      le_rfl 0 1
    rw [cpow_zero, cpow_one, mul_one] at e2 e3
    have h3 : f 1 - ∑ n ∈ Finset.range N, LSeries.term F.coeff 1 n = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_right
        (sub_ne_zero.mpr (ofReal_injective.ne hMN.ne' : ((N : ℝ) : ℂ) ≠ M))
      linear_combination e2 - e3
    have e4 := e1 s
    rw [h3, zero_mul] at e4
    refine sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_right ?_)
    simp [cpow_eq_zero_iff, (by linarith : M ≠ 0)]
  refine ⟨max 2 (⌊F.Q ^ (2 : ℝ)⌋₊ + 1), fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hn
  have h3 : F.Q ^ (2 : ℝ) < n := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h2)
  have h4 := hpoly (n + 1) (by omega) (h3.trans (by simp)) 0
  rw [Finset.sum_range_succ, ← hpoly n h1 h3, left_eq_add] at h4
  simpa [LSeries.term_of_ne_zero (by omega : n ≠ 0)] using h4

/-- If only finitely many Dirichlet coefficients of `F` are nonzero, then the series of the
logarithm of `F` converges absolutely for `Re s > θ`. -/
private lemma summable_eulerCoeff_of_coeff_eq_zero (F : SelbergClassFunction) {b : ℕ → ℂ}
    {σ₀ : ℝ} (hb : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable b s ∧ F.toFun s = exp (LSeries b s))
    (hpp : ∀ n, b n ≠ 0 → IsPrimePow n) {θ C : ℝ} (hC : ∀ n : ℕ, ‖b n‖ ≤ C * (n : ℝ) ^ θ)
    {N₀ : ℕ} (hN₀ : ∀ n, N₀ ≤ n → F.coeff n = 0) {σ : ℝ} (hσ : θ < σ) : LSeriesSummable b σ := by
  refine summable_of_primePow hpp hC hσ (summable_of_hasFiniteSupport ?_)
  refine ((Set.finite_lt_nat N₀).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p hp ↦ ?_
  by_contra hpN
  have h0 (k : ℕ) : b ((p : ℕ) ^ (k + 1)) = 0 := by
    refine eulerCoeff_eq_zero F hb (Nat.one_lt_pow (by omega) p.prop.one_lt) fun d hd hd1 ↦ ?_
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow p.prop).mp hd
    exact hN₀ _ ((not_lt.mp hpN).trans (Nat.le_self_pow (fun hi ↦ hd1 (by rw [hi, pow_zero])) _))
  exact hp (by simp [LSeries.norm_term_eq, h0])

/-- A function of the Selberg class whose functional equation has no Gamma factor equals `1` at
every `s ≠ 1`. -/
private lemma toFun_eq_one (F : SelbergClassFunction) (hr : F.r = 0) {s : ℂ} (hs : s ≠ 1) :
    F.toFun s = 1 := by
  have hQ := F.Q_pos
  obtain ⟨f, hf, hfF, hfe⟩ := exists_entire F hr
  obtain ⟨N₀, hN₀⟩ := exists_coeff_eq_zero F hf hfF hfe
  obtain ⟨b, hpp, ⟨θ, hθ, C, hC⟩, σ₀, hb⟩ := F.eulerProduct
  have hsum (σ : ℝ) (hσ : θ < σ) := summable_eulerCoeff_of_coeff_eq_zero F hb hpp hC hN₀ hσ
  have hexp (s : ℂ) (h : 1 / 2 ≤ s.re) : f s = exp (LSeries b s) := by
    refine eq_exp_lseries (σ₀ := max 1 σ₀) (fun w _ ↦ hf w) hsum (fun w hw ↦ ?_) (hθ.trans_le h)
    obtain ⟨h1, h2⟩ := max_lt_iff.mp hw
    rw [hfF w fun h ↦ by simp [h] at h1]
    exact (hb w h2).2
  -- bounds for `f` and `1 / f` on the two sides of the line `Re s = 1 / 2`
  set B : ℝ := ∑' n, ‖LSeries.term b (1 / 2 : ℝ) n‖ with hB
  have hright (s : ℂ) (h : 1 / 2 ≤ s.re) : ‖f s‖ ≤ Real.exp B ∧ ‖(f s)⁻¹‖ ≤ Real.exp B := by
    have h1 : ‖LSeries b s‖ ≤ B := tsum_of_norm_bounded (hsum _ hθ).norm.hasSum
      (LSeries.norm_term_le_of_re_le_re _ (by simpa using h))
    have h2 := abs_le.mp ((abs_re_le_norm _).trans h1)
    rw [hexp s h, ← exp_neg, norm_exp, norm_exp, neg_re]
    exact ⟨Real.exp_le_exp.mpr h2.2, Real.exp_le_exp.mpr (by linarith)⟩
  have hhalf {s : ℂ} (h : s.re ≤ 1 / 2) : 1 / 2 ≤ (1 - (starRingEnd ℂ) s).re := by
    rw [sub_re, one_re, conj_re]
    linarith
  have hnorm := norm_eq_of_functionalEquation F hfe
  have hne (s : ℂ) : f s ≠ 0 := by
    rcases le_total (1 / 2) s.re with h | h
    · exact hexp s h ▸ exp_ne_zero _
    · rw [← norm_pos_iff, hnorm, hexp _ (hhalf h)]
      exact mul_pos (norm_pos_iff.mpr (exp_ne_zero _)) (Real.rpow_pos_of_pos hQ _)
  have hconst (s w : ℂ) : f s = f w := by
    rcases le_total F.Q 1 with hQ1 | hQ1
    · refine hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨Real.exp B, ?_⟩) s w
      rintro _ ⟨z, rfl⟩
      rcases le_total (1 / 2) z.re with h | h
      · exact (hright z h).1
      · rw [hnorm]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one hQ.le hQ1
          (by linarith))).trans (hright _ (hhalf h)).1
    · refine inv_injective ((hf.fun_inv hne).apply_eq_apply_of_bounded
        (isBounded_iff_forall_norm_le.mpr ⟨Real.exp B, ?_⟩) s w)
      rintro _ ⟨z, rfl⟩
      rcases le_total (1 / 2) z.re with h | h
      · exact (hright z h).2
      · dsimp only
        rw [norm_inv, hnorm, mul_inv, ← norm_inv]
        exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀
          (Real.one_le_rpow hQ1 (by linarith)))).trans (hright _ (hhalf h)).2
  have hlim := LSeries.tendsto_atTop ((abscissa_coeff_le F).trans_lt (EReal.coe_lt_top _))
  rw [F.coeff_one] at hlim
  rw [← hfF s hs]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [(F.lseries x (by simpa using hx)).2, ← hfF x (by exact_mod_cast hx.ne')]
  exact hconst s x

end SelbergClassFunction

open SelbergClassFunction

public section

/-- **Asymptotics of the derivatives of the reflected function (Lemma 2).** Let $F$ be a function
in the Selberg class with Gamma-factor data $\lambda_j$, $\mu_j$ for $1 \le j \le r$, conductor
$Q$, root number $\omega$ and degree $d_F = 2 \sum_j \lambda_j$, let $k \ge 1$ and let $c > 1$.
Write $\log$ for the principal branch of the logarithm and put

$$M(s) = \frac{d_F^k}{\pi^r \omega} Q^{2s - 1}
\prod_{j=1}^r \Gamma(\lambda_j s + \mu_j) \Gamma(\lambda_j s + 1 - \lambda_j - \bar\mu_j)
\prod_{j=1}^r \sin\bigl(\pi (\lambda_j + \bar\mu_j - \lambda_j s)\bigr) (\log s)^k F(s).$$

Let $G(w) = \overline{F(1 - \bar w)}$ and let $G^{(k)}$ be its $k$-th derivative. Then there are
real numbers $\tau$ and $C$ such that $|G^{(k)}(s) - M(s)| \le C |M(s)| / |\log s|$ for every
$s \in \mathbb{C}$ with $\operatorname{Re} s > c$ and $|\operatorname{Im} s| \ge \tau$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Lemma 2 (`integers-2024-A11-lem-2`). -/
theorem SelbergClassFunction.iteratedDeriv_reflected_asymptotic
    (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 1 < c) :
    let M : ℂ → ℂ := fun s ↦
      (F.degree : ℂ) ^ k / ((Real.pi : ℂ) ^ F.r * F.omega) * (F.Q : ℂ) ^ (2 * s - 1) *
        (∏ j, Complex.Gamma ((F.lam j : ℂ) * s + F.mu j) *
          Complex.Gamma ((F.lam j : ℂ) * s + 1 - F.lam j - (starRingEnd ℂ) (F.mu j))) *
        (∏ j, Complex.sin (Real.pi * (-(F.lam j : ℂ) * s + F.lam j + (starRingEnd ℂ) (F.mu j)))) *
        Complex.log s ^ k * F.toFun s
    ∃ τ C : ℝ, ∀ s : ℂ, c < s.re → τ ≤ |s.im| →
      ‖iteratedDeriv k (fun w ↦ (starRingEnd ℂ) (F.toFun (1 - (starRingEnd ℂ) w))) s - M s‖ ≤
        C * ‖M s‖ / ‖Complex.log s‖ := by
  intro M
  have hk0 : k ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos F.r with hr | hr
  · have : IsEmpty (Fin F.r) := by rw [hr]; infer_instance
    refine ⟨0, 0, fun s hs _ ↦ ?_⟩
    have hM : M s = 0 := by simp [M, degree, hk0]
    have hG : reflected F.toFun =ᶠ[𝓝 s] fun _ ↦ 1 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      rw [reflected, toFun_eq_one F hr, map_one]
      intro h
      have : w = 0 := by simpa using h
      rw [this, Complex.zero_re] at hw
      linarith
    change ‖iteratedDeriv k (reflected F.toFun) s - M s‖ ≤ _
    rw [hM, hG.iteratedDeriv_eq, iteratedDeriv_const]
    simp [hk0]
  · have : Nonempty (Fin F.r) := ⟨⟨0, hr⟩⟩
    have hd : 0 < F.degree :=
      mul_pos two_pos (Finset.sum_pos (fun j _ ↦ F.lam_pos j) Finset.univ_nonempty)
    have hne (c' : ℝ) (hc' : 1 < c') : ∀ᶠ s in ends c',
        AnalyticAt ℂ (reflected F.toFun) s ∧ reflected F.toFun s ≠ 0 := by
      filter_upwards [eventually_ends_nhds ((eventually_ends_lt_re c').and (eventually_far F c'))]
        with s hs
      have h (w : ℂ) (hw : ∀ᶠ u in 𝓝 w, c' < u.re ∧ Far F u) :=
        logDeriv_reflected F (hw.mono fun _ ↦ And.right) (hc'.trans hw.self_of_nhds.1)
      exact ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (hs.eventually_nhds.mono fun w hw ↦ (h w hw).1), (h s hs).2.1⟩
    obtain ⟨C, hC⟩ := (isBigO_iteratedDeriv_div hne
      (fun c' hc' ↦ isBigO_logDeriv_reflected F hc') k c hc).bound
    obtain ⟨τ, hτ⟩ := eventually_ends.mp
      (((hC.and (hne c hc)).and (eventually_far F c)).and (eventually_one_le_norm_log c))
    refine ⟨τ, C / F.degree ^ k, fun s hs hs' ↦ ?_⟩
    obtain ⟨⟨⟨h1, -, h2⟩, h3⟩, h4⟩ := hτ s hs hs'
    have hL : 0 < ‖Complex.log s‖ := by linarith
    have hM : M s = (F.degree * Complex.log s) ^ k * reflected F.toFun s := mainTerm_eq F k h3
    have hMn : ‖M s‖ = F.degree ^ k * ‖Complex.log s‖ ^ k * ‖reflected F.toFun s‖ := by
      rw [hM, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, mul_pow]
    have h5 : iteratedDeriv k (reflected F.toFun) s - M s = (iteratedDeriv k (reflected F.toFun) s /
        reflected F.toFun s - (F.degree * Complex.log s) ^ k) * reflected F.toFun s := by
      rw [hM, sub_mul, div_mul_cancel₀ _ h2]
    have hdk : F.degree ^ k ≠ 0 := (pow_pos hd k).ne'
    rw [norm_mul, norm_pow] at h1
    change ‖iteratedDeriv k (reflected F.toFun) s - M s‖ ≤ _
    rw [h5, norm_mul, hMn, le_div_iff₀ hL, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (le_of_eq ?_)
    field_simp

end

end MetaMathlibExt
