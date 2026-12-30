/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.EnergyMomentsAux
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries

/-!
# Energy and moments of exponential sums

This file proves the first steps of the energy bound of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§11)][guth2024largevalues]:

* Lemma 11.3: a Dirichlet polynomial $D(t) = \sum_{N \le n \le 2N} b_n n^{it}$ with
  $|b_n| \le 1$ is controlled by its average over a window of length $T^{\eta}$ around $t$;
* Lemma 11.4: the additive energy of a $1$-separated set on which $|D| \ge N^{\sigma}$ is
  bounded by $T^{\eta} N^{-2\sigma} \sum_{n_1, n_2} |R(n_1/n_2)|^3$;
* Lemma 11.7: the exponential sum $R(v) = \sum_{t \in W} v^{it}$ of a $1$-separated set $W$
  in an interval of length $T$ is controlled by its average over a window of length
  $T^{\eta}/T$ around $v$;
* Lemma 11.8: the part of $\sum_{n_1, n_2} |R(n_1/n_2)|^3$ with $\gcd(n_1, n_2) \le D$ is at
  most $T^{\eta}(DT + N^2)|W|^{1/2} E(W)^{1/2}$; it is first derived from the second and fourth
  moment bounds for $R$ (Lemmas 8.2 and 8.3) and then stated unconditionally.

Lemmas 11.3 and 11.7 both come from the local average bound for exponential sums with
frequencies in an interval. For Lemma 11.8 the second moment bound for $T^{\varepsilon}$-separated
sets is transferred to $1$-separated sets by splitting $W$ according to $\lfloor t \rfloor$
modulo $\lceil T^{\varepsilon} \rceil + 1$, at the cost of a factor $3 T^{\varepsilon}$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped Real

/-! ### Lemma 11.3 -/

private theorem natCast_cpow_I_mul_eq {n : ℕ} (hn : 0 < n) (u : ℝ) :
    (n : ℂ) ^ (I * u) = cexp (↑(Real.log n * u) * I) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← ofReal_natCast,
    ← ofReal_log (Nat.cast_nonneg n)]
  push_cast
  ring_nf

-- `T^{η j} ≥ T^{101}` once `j ≥ 101/η`.
private theorem rpow_le_pow_ceil {T η : ℝ} (hT : 1 ≤ T) (hη : 0 < η) :
    T ^ (101 : ℝ) ≤ (T ^ η) ^ ⌈101 / η⌉₊ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hT ?_
  have := Nat.le_ceil (101 / η)
  rw [div_le_iff₀ hη] at this
  linarith

-- `B S / X ≤ 2 B T^{-100}` when `S ≤ 2T` and `X ≥ T^{101}`.
private theorem tail_le {B S X T : ℝ} (hB : 0 ≤ B) (hS : S ≤ 2 * T) (hT : 1 ≤ T)
    (hX : T ^ (101 : ℝ) ≤ X) : B * S / X ≤ 2 * B * T ^ (-100 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have h101 : T ^ (101 : ℝ) = T * T ^ (100 : ℝ) := by
    rw [show (101 : ℝ) = 1 + 100 by norm_num, Real.rpow_add hT0, Real.rpow_one]
  have hpos : 0 < T ^ (101 : ℝ) := by positivity
  rw [Real.rpow_neg hT0.le, div_le_iff₀ (hpos.trans_le hX)]
  have hS0 : B * S ≤ B * (2 * T) := mul_le_mul_of_nonneg_left hS hB
  have hX' : 2 * B * (T ^ (100 : ℝ))⁻¹ * T ^ (101 : ℝ) ≤ 2 * B * (T ^ (100 : ℝ))⁻¹ * X :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have : 2 * B * (T ^ (100 : ℝ))⁻¹ * T ^ (101 : ℝ) = B * (2 * T) := by
    rw [h101]; field_simp
  linarith

/-- **Dirichlet polynomials do not vary too fast.** Lemma 11.3 of Guth and Maynard in the
following form, with the error term inside the integral. For every
$\eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$, coefficients
$|b_n| \le 1$ and real $t$, the polynomial $D(u) = \sum_{N \le n \le 2N} b_n n^{iu}$ satisfies
$|D(t)| \le C \int_{t - T^{\eta}}^{t + T^{\eta}} (|D(u)| + C T^{-100})\, du$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.3)][guth2024largevalues]. -/
public theorem localAverageBound : LocalAverageBound := by
  intro η hη
  obtain ⟨A, B, hA0, hB0, hAB⟩ := exists_norm_sum_mul_cexp_le_integral ⌈101 / η⌉₊
  set C : ℝ := max (max A (2 * B)) 1 with hC
  refine ⟨C, fun N b T t hN hNT hb => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : 1 ≤ T := hN1.trans hNT
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have hD : ∀ u : ℝ, ∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * u) =
      ∑ n ∈ Finset.Icc N (2 * N), b n * cexp (↑(Real.log n * u) * I) := fun u =>
    Finset.sum_congr rfl fun n hn => by
      rw [natCast_cpow_I_mul_eq (by have := (Finset.mem_Icc.mp hn).1; omega)]
  simp_rw [hD]
  set F : ℝ → ℝ := fun u => ‖∑ n ∈ Finset.Icc N (2 * N), b n * cexp (↑(Real.log n * u) * I)‖
    with hF
  have hlam : ∀ n ∈ Finset.Icc N (2 * N),
      Real.log n ∈ Set.Icc (Real.log N) (Real.log N + 1) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have h1' : (N : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 2 * N := by exact_mod_cast h2
    refine ⟨Real.log_le_log (by linarith) h1', ?_⟩
    calc Real.log n ≤ Real.log (2 * N) := Real.log_le_log (by linarith) h2'
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log N + 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have key := hAB (Finset.Icc N (2 * N)) b (fun n => Real.log n) (Real.log N) 1 one_pos hlam t
    (T ^ η) (by linarith)
  rw [mul_one, one_mul] at key
  have hS : ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ≤ 2 * T := by
    calc ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ≤ ∑ n ∈ Finset.Icc N (2 * N), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hb n
      _ = N + 1 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          push_cast [show 2 * N + 1 - N = N + 1 by omega]
          ring
      _ ≤ 2 * T := by linarith
  have htail := tail_le hB0 hS hT (rpow_le_pow_ceil hT hη)
  have hFint : IntervalIntegrable F volume (t - T ^ η) (t + T ^ η) := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [hF]
    fun_prop
  have hint0 : 0 ≤ ∫ u in (t - T ^ η)..(t + T ^ η), F u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => norm_nonneg _
  have hsplit : ∫ u in (t - T ^ η)..(t + T ^ η), (F u + C * T ^ (-100 : ℝ)) =
      (∫ u in (t - T ^ η)..(t + T ^ η), F u) + 2 * T ^ η * (C * T ^ (-100 : ℝ)) := by
    rw [intervalIntegral.integral_add hFint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hCA : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCB : 2 * B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  have hTneg : 0 ≤ T ^ (-100 : ℝ) := by positivity
  change F t ≤ C * ∫ u in (t - T ^ η)..(t + T ^ η), (F u + C * T ^ (-100 : ℝ))
  rw [hsplit]
  have h2 : 2 * B ≤ C * (2 * T ^ η * C) := by
    have h3 : C ≤ C * C := le_mul_of_one_le_right (by linarith) hC1
    have h4 : C * C ≤ C * (2 * T ^ η * C) := by
      have : C ≤ 2 * T ^ η * C := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    linarith
  have key' : F t ≤ A * (∫ u in (t - T ^ η)..(t + T ^ η), F u) +
      2 * B * T ^ (-100 : ℝ) := key.trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hCA hint0, mul_le_mul_of_nonneg_right h2 hTneg]


/-! ### Elementary facts about $R$ -/

private theorem measurable_expSum (W : Finset ℝ) : Measurable (expSum W) := by
  unfold expSum
  fun_prop

private theorem intervalIntegrable_norm_expSum_pow (W : Finset ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun v => ‖expSum W v‖ ^ k) volume a b := by
  refine (intervalIntegrable_const (c := (W.card : ℝ) ^ k)).mono_fun'
    ((measurable_expSum W).norm.pow_const k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  simp only [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_expSum_le_card W v) k

-- For `v > 0`, `|v|^{it} = e^{i t log v}`.
private theorem expSum_eq_of_pos (W : Finset ℝ) {v : ℝ} (hv : 0 < v) :
    expSum W v = ∑ t ∈ W, (1 : ℂ) * cexp (↑(t * Real.log v) * I) := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [abs_of_pos hv, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hv.ne'), ← ofReal_log hv.le,
    one_mul]
  push_cast
  ring_nf

private theorem card_le_two_mul (W : Finset ℝ) {T₀ T : ℝ} (hT : 1 ≤ T)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W 1) : (W.card : ℝ) ≤ 2 * T := by
  have := card_le_add_one_of_separated (by linarith) hW hsep
  linarith

/-! ### Lemma 11.7 -/

/-- **$R$ is locally constant at scale $1/T$.** For every
$\eta > 0$ and every $c \ge 1$ there is $C$ such that for real $T \ge 1$, every $1$-separated
finite set $W$ contained in an interval of length $T$ and every $v \in [1/c, c]$,
$|R_W(v)| \le C T \int_{v - T^{\eta}/T}^{v + T^{\eta}/T} |R_W(v')| \, dv' + C T^{-100}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.7)][guth2024largevalues]. -/
public theorem expSumLocalAverageBound : ExpSumLocalAverageBound := by
  intro η hη c hc
  set η' : ℝ := min η (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  set j : ℕ := ⌈101 / η'⌉₊ with hj
  obtain ⟨A, B, hA0, hB0, hAB⟩ := exists_norm_sum_mul_cexp_le_integral j
  set C : ℝ := max (A * Real.exp 1 * c) (2 * (B * (2 * c) ^ j)) with hC
  refine ⟨C, fun T T₀ v W hT hW hsep hv => ?_⟩
  have hc0 : 0 < c := by linarith
  have hT0 : 0 < T := by linarith
  have hv0 : 0 < v := (inv_pos.mpr hc0).trans_le hv.1
  have hvc : v ≤ c := hv.2
  have hvinv : 1 / v ≤ c := by
    rw [div_le_iff₀ hv0]
    have := hv.1
    rw [inv_le_iff_one_le_mul₀ hc0] at this
    linarith
  set w : ℝ := T ^ η' / (2 * c * T) with hw
  have hTη' : T ^ η' ≤ T := by
    calc T ^ η' ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = T := Real.rpow_one T
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    nlinarith
  have hTηη : T ^ η' ≤ T ^ η := Real.rpow_le_rpow_of_exponent_le hT hη'η
  -- The local average bound in the variable `log v`.
  have key := hAB W (fun _ => 1) (fun t => t) T₀ T hT0 hW (Real.log v) w hw0
  rw [← expSum_eq_of_pos W hv0] at key
  set G : ℝ → ℝ := fun y => ‖∑ t ∈ W, (1 : ℂ) * cexp (↑(t * y) * I)‖ with hG
  have hGc : Continuous G := by simp only [hG]; fun_prop
  set x : ℝ := Real.log v with hx
  have hxv : Real.exp x = v := Real.exp_log hv0
  -- Step 1: insert the Jacobian `e^y`.
  have h1 : ∫ y in (x - w)..(x + w), G y ≤
      Real.exp w / v * ∫ y in (x - w)..(x + w), G y * Real.exp y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hGc.intervalIntegrable _ _)
      ((continuous_const.mul (hGc.mul Real.continuous_exp)).intervalIntegrable _ _)
      fun y hy => ?_
    have hGy : 0 ≤ G y := norm_nonneg _
    have hey : v ≤ Real.exp w * Real.exp y := by
      rw [← Real.exp_add, ← hxv]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    have : 1 ≤ Real.exp w / v * Real.exp y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hv0]; linarith
    nlinarith
  -- Step 2: substitute `v' = e^y`.
  have h2 : ∫ y in (x - w)..(x + w), G y * Real.exp y =
      ∫ v' in (v * Real.exp (-w))..(v * Real.exp w), ‖expSum W v'‖ := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := x - w) (b := x + w)
      (f := Real.exp) (f' := Real.exp) (g := fun v' => G (Real.log v'))
      (fun y _ => Real.hasDerivAt_exp y) Real.continuous_exp.continuousOn
      (hGc.comp_continuousOn (Real.continuousOn_log.mono fun z hz => by
        obtain ⟨y, -, rfl⟩ := hz
        exact (Real.exp_pos y).ne'))
    simp only [Function.comp, Real.log_exp] at hsub
    rw [hsub, Real.exp_sub, Real.exp_add, hxv, Real.exp_neg, div_eq_mul_inv]
    refine intervalIntegral.integral_congr fun v' hv' => ?_
    have hpos : 0 < v' := by
      rw [Set.uIcc_of_le (by
        have : 0 < Real.exp w := Real.exp_pos w
        rw [← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hv0.le)] at hv'
      exact lt_of_lt_of_le (by positivity) hv'.1
    simp only [hG, expSum_eq_of_pos W hpos]
  -- Step 3: enlarge the window.
  have hlow : v - T ^ η / T ≤ v * Real.exp (-w) := by
    have := Real.abs_exp_sub_one_le (x := -w) (by rw [abs_neg, abs_of_pos hw0]; exact hw1)
    rw [abs_neg, abs_of_pos hw0] at this
    have h5 : v * (1 - Real.exp (-w)) ≤ c * (2 * w) := by
      have : 1 - Real.exp (-w) ≤ 2 * w := by linarith [neg_abs_le (Real.exp (-w) - 1)]
      exact mul_le_mul hvc this (by linarith [Real.exp_le_one_iff.mpr (by linarith : -w ≤ 0)])
        hc0.le
    have h6 : c * (2 * w) = T ^ η' / T := by rw [hw]; field_simp
    have h7 : T ^ η' / T ≤ T ^ η / T := div_le_div_of_nonneg_right hTηη hT0.le
    nlinarith
  have hupp : v * Real.exp w ≤ v + T ^ η / T := by
    have := Real.abs_exp_sub_one_le (x := w) (by rw [abs_of_pos hw0]; exact hw1)
    rw [abs_of_pos hw0] at this
    have h5 : v * (Real.exp w - 1) ≤ c * (2 * w) := by
      have : Real.exp w - 1 ≤ 2 * w := (le_abs_self _).trans this
      exact mul_le_mul hvc this (by linarith [Real.add_one_le_exp w]) hc0.le
    have h6 : c * (2 * w) = T ^ η' / T := by rw [hw]; field_simp
    have h7 : T ^ η' / T ≤ T ^ η / T := div_le_div_of_nonneg_right hTηη hT0.le
    nlinarith
  have hmid : v * Real.exp (-w) ≤ v * Real.exp w :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hv0.le
  have h3 : ∫ v' in (v * Real.exp (-w))..(v * Real.exp w), ‖expSum W v'‖ ≤
      ∫ v' in (v - T ^ η / T)..(v + T ^ η / T), ‖expSum W v'‖ := by
    refine intervalIntegral.integral_mono_interval hlow hmid hupp
      (Filter.Eventually.of_forall fun v' => norm_nonneg _) ?_
    simpa using intervalIntegrable_norm_expSum_pow W 1 (v - T ^ η / T) (v + T ^ η / T)
  set J : ℝ := ∫ v' in (v - T ^ η / T)..(v + T ^ η / T), ‖expSum W v'‖ with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith [hlow, hmid, hupp])
    fun v' _ => norm_nonneg _
  have hexp : Real.exp w / v ≤ Real.exp 1 * c := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (Real.exp_le_exp.mpr hw1) hvinv (by positivity) (Real.exp_pos 1).le
  have hmain : A * T * ∫ y in (x - w)..(x + w), G y ≤ A * Real.exp 1 * c * T * J := by
    have h0 : 0 ≤ A * T := by positivity
    calc A * T * ∫ y in (x - w)..(x + w), G y
        ≤ A * T * (Real.exp w / v * J) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) h0
          rw [h2]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ A * T * (Real.exp 1 * c * J) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hJ0) h0
      _ = A * Real.exp 1 * c * T * J := by ring
  -- The tail.
  have hcard := card_le_two_mul W hT hW hsep
  have htail : B * (∑ t ∈ W, ‖(1 : ℂ)‖) / (T * w) ^ j ≤
      2 * (B * (2 * c) ^ j) * T ^ (-100 : ℝ) := by
    have hTw : T * w = T ^ η' / (2 * c) := by rw [hw]; field_simp
    have hS : ∑ t ∈ W, ‖(1 : ℂ)‖ = W.card := by simp
    rw [hTw, hS, div_pow]
    have := tail_le (B := B * (2 * c) ^ j) (by positivity) hcard hT (rpow_le_pow_ceil hT hη'0)
    calc B * (W.card : ℝ) / ((T ^ η') ^ j / (2 * c) ^ j)
        = B * (2 * c) ^ j * W.card / (T ^ η') ^ j := by field_simp
      _ ≤ _ := this
  have hCA : A * Real.exp 1 * c ≤ C := le_max_left _ _
  have hCB : 2 * (B * (2 * c) ^ j) ≤ C := le_max_right _ _
  have hTneg : 0 ≤ T ^ (-100 : ℝ) := by positivity
  have key' : ‖expSum W v‖ ≤ A * Real.exp 1 * c * T * J + 2 * (B * (2 * c) ^ j) * T ^ (-100 : ℝ) :=
    key.trans (add_le_add hmain htail)
  have hTJ : 0 ≤ T * J := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hCA hTJ, mul_le_mul_of_nonneg_right hCB hTneg]

/-! ### The discrete third moment identity -/

private theorem sum_comm₃ {α β γ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β)
    (C : Finset γ) (f : α → β → γ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c = ∑ b ∈ B, ∑ c ∈ C, ∑ a ∈ A, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem cexp_conj (θ : ℝ) : starRingEnd ℂ (cexp (↑θ * I)) = cexp (↑(-θ) * I) := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf

-- The third moment identity behind Lemma 11.4.
private theorem sum_norm_sq_shift_le {N : ℕ} (hN : 1 ≤ N) {b : ℕ → ℂ}
    (hb : ∀ n, ‖b n‖ ≤ 1) (W : Finset ℝ) (u : ℝ) :
    ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
      ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * ↑(t₁ + t₂ - t₃ + u))‖ ^ 2 ≤
      ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
        ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 := by
  set S := Finset.Icc N (2 * N) with hS
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega
  set L : ℕ → ℕ → ℝ := fun n₁ n₂ => Real.log n₁ - Real.log n₂ with hL
  have hR : ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      expSum W ((n₁ : ℝ) / n₂) = ∑ t ∈ W, cexp (↑(t * L n₁ n₂) * I) := by
    intro n₁ h₁ n₂ h₂
    have h₁' : (0 : ℝ) < n₁ := by exact_mod_cast hpos n₁ h₁
    have h₂' : (0 : ℝ) < n₂ := by exact_mod_cast hpos n₂ h₂
    rw [expSum_eq_of_pos W (div_pos h₁' h₂'), Real.log_div h₁'.ne' h₂'.ne']
    simp only [one_mul, hL]
  have hD2 : ∀ y : ℝ, ((‖∑ n ∈ S, b n * (n : ℂ) ^ (I * ↑y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, b n₁ * starRingEnd ℂ (b n₂) * cexp (↑(y * L n₁ n₂) * I) := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ => ?_
    rw [natCast_cpow_I_mul_eq (hpos n₁ h₁), natCast_cpow_I_mul_eq (hpos n₂ h₂), map_mul,
      cexp_conj]
    have : cexp (↑(Real.log n₁ * y) * I) * cexp (↑(-(Real.log n₂ * y)) * I) =
        cexp (↑(y * L n₁ n₂) * I) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [hL]
      push_cast
      ring
    rw [← this]
    ring
  have hB : ∀ n₁ ∈ S, ∀ n₂ ∈ S, ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
      cexp (↑((t₁ + t₂ - t₃ + u) * L n₁ n₂) * I) =
      cexp (↑(u * L n₁ n₂) * I) * (expSum W ((n₁ : ℝ) / n₂) * expSum W ((n₁ : ℝ) / n₂) *
        starRingEnd ℂ (expSum W ((n₁ : ℝ) / n₂))) := by
    intro n₁ h₁ n₂ h₂
    rw [hR n₁ h₁ n₂ h₂, map_sum, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₃ _ => ?_
    rw [cexp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hA : ((∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
      ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * ↑(t₁ + t₂ - t₃ + u))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ S, ∑ n₂ ∈ S, b n₁ * starRingEnd ℂ (b n₂) *
        (cexp (↑(u * L n₁ n₂) * I) * (expSum W ((n₁ : ℝ) / n₂) * expSum W ((n₁ : ℝ) / n₂) *
          starRingEnd ℂ (expSum W ((n₁ : ℝ) / n₂)))) := by
    simp only [Complex.ofReal_sum, hD2]
    simp only [sum_comm₃ W S S]
    refine Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ => ?_
    rw [← hB n₁ h₁ n₂ h₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.mul_sum]
  have hnonneg : 0 ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
      ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * ↑(t₁ + t₂ - t₃ + u))‖ ^ 2 := by positivity
  rw [← Real.norm_of_nonneg hnonneg, ← Complex.norm_real, hA]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
    norm_exp_ofReal_mul_I, one_mul]
  have h1 := hb n₁
  have h2 := hb n₂
  have h3 : 0 ≤ ‖expSum W ((n₁ : ℝ) / n₂)‖ := norm_nonneg _
  have h4 : 0 ≤ ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 := by positivity
  calc ‖b n₁‖ * ‖b n₂‖ * (‖expSum W ((n₁ : ℝ) / n₂)‖ * ‖expSum W ((n₁ : ℝ) / n₂)‖ *
        ‖expSum W ((n₁ : ℝ) / n₂)‖) = ‖b n₁‖ * ‖b n₂‖ * ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 := by
        ring
    _ ≤ 1 * 1 * ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 := by gcongr
    _ = _ := by ring


/-! ### Lemma 11.4 -/

-- Cauchy–Schwarz on an interval: `(∫ f)² ≤ (b - a) ∫ f²`.
private theorem sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hba : 0 < b - a := by linarith
  set J := ∫ x in a..b, f x with hJ
  set m := J / (b - a) with hm
  have hle : ∫ x in a..b, (2 * m * f x - m ^ 2) ≤ ∫ x in a..b, f x ^ 2 :=
    intervalIntegral.integral_mono_on hab ((hf.const_mul _).sub intervalIntegrable_const) hf2
      fun x _ => by nlinarith [sq_nonneg (f x - m)]
  rw [intervalIntegral.integral_sub (hf.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
  have e : 2 * m * J - (b - a) * m ^ 2 = J ^ 2 / (b - a) := by rw [hm]; field_simp; ring
  rw [e, div_le_iff₀ hba] at hle
  linarith

private theorem continuous_dirichlet (N : ℕ) (hN : 1 ≤ N) (b : ℕ → ℂ) :
    Continuous fun y : ℝ => ∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * ↑y) := by
  have : (fun y : ℝ => ∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * ↑y)) =
      fun y : ℝ => ∑ n ∈ Finset.Icc N (2 * N), b n * cexp (↑(Real.log n * y) * I) :=
    funext fun y => Finset.sum_congr rfl fun n hn => by
      rw [natCast_cpow_I_mul_eq (by have := (Finset.mem_Icc.mp hn).1; omega)]
  rw [this]
  fun_prop

private theorem expSum_one (W : Finset ℝ) : expSum W 1 = W.card := by
  simp [expSum]

-- `|W|^3` is the diagonal term `n_1 = n_2 = N` of the discrete third moment.
private theorem card_pow_three_le (W : Finset ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (W.card : ℝ) ^ 3 ≤ ∑ n₁ ∈ Finset.Icc N (2 * N), ∑ n₂ ∈ Finset.Icc N (2 * N),
      ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 := by
  have hNmem : N ∈ Finset.Icc N (2 * N) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine le_trans ?_ (Finset.single_le_sum (fun n₁ _ => Finset.sum_nonneg fun n₂ _ =>
    by positivity) hNmem)
  refine le_trans ?_ (Finset.single_le_sum (fun n₂ _ => by positivity) hNmem)
  rw [div_self hN0, expSum_one, Complex.norm_natCast]

/-- **Energy controlled by a discrete third moment.** The local average bound for Dirichlet
polynomials (Lemma 11.3) implies: for every $\eta > 0$ there is $C$ such that for natural
$N \ge 1$, real $T \ge N$, coefficients $|b_n| \le 1$, real $\sigma$, and every
$1$-separated finite set $W$ contained in an interval of length $T$ on which
$|\sum_{N \le n \le 2N} b_n n^{it}| \ge N^{\sigma}$,
$E(W) \le C T^{\eta} N^{-2\sigma} \sum_{N \le n_1, n_2 \le 2N} |R_W(n_1/n_2)|^3$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.4)][guth2024largevalues]. -/
public theorem energyCubicMomentBound_of_localAverageBound (h : LocalAverageBound) :
    EnergyCubicMomentBound := by
  intro η hη
  set η₁ : ℝ := min (η / 2) 1 with hη₁
  have hη₁0 : 0 < η₁ := lt_min (by linarith) one_pos
  obtain ⟨C₀, hC₀⟩ := h η₁ hη₁0
  set C₁ : ℝ := |C₀| with hC₁
  have hC₁0 : 0 ≤ C₁ := abs_nonneg _
  refine ⟨48 * C₁ ^ 2 + 24 * C₁ ^ 4, fun N b σ T T₀ W hN hNT hb hW hsep hlarge => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hT : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  set S := Finset.Icc N (2 * N) with hS
  set D : ℝ → ℝ := fun y => ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * ↑y)‖ with hD
  have hDc : Continuous D := (continuous_dirichlet N hN b).norm
  have hD0 : ∀ y, 0 ≤ D y := fun y => norm_nonneg _
  set ρ : ℝ := T ^ η₁ with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hT hη₁0.le
  have hρT : ρ ≤ T := by
    calc ρ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (min_le_right _ _)
      _ = T := Real.rpow_one T
  have hρ2 : ρ ^ 2 ≤ T ^ η := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith [min_le_left (η / 2) 1])
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have hTneg : T ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hρe : ρ * T ^ (-100 : ℝ) ≤ 1 := by
    have h1 : ρ * T ^ (-100 : ℝ) ≤ T * T ^ (-100 : ℝ) :=
      mul_le_mul_of_nonneg_right hρT (by positivity)
    have h2 : T * T ^ (-100 : ℝ) = T ^ (-99 : ℝ) := by
      rw [show (-99 : ℝ) = 1 + -100 by norm_num, Real.rpow_add hT0, Real.rpow_one]
    have h3 : T ^ (-99 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
    linarith
  -- Pointwise: `D(t)^2 ≤ 4 C₁² ρ ∫_{a - 2ρ}^{a + 2ρ} D² + 8 C₁⁴` whenever `|a - t| ≤ 1`.
  have hpt : ∀ t a : ℝ, |a - t| ≤ 1 →
      D t ^ 2 ≤ 4 * C₁ ^ 2 * ρ * (∫ y in (a - 2 * ρ)..(a + 2 * ρ), D y ^ 2) + 8 * C₁ ^ 4 := by
    intro t a hat
    have hloc := hC₀ N b T t hN hNT hb
    have hint : IntervalIntegrable D volume (t - ρ) (t + ρ) := hDc.intervalIntegrable _ _
    have hsplit : ∫ u in (t - ρ)..(t + ρ), (D u + C₀ * T ^ (-100 : ℝ)) =
        (∫ u in (t - ρ)..(t + ρ), D u) + 2 * ρ * (C₀ * T ^ (-100 : ℝ)) := by
      rw [intervalIntegral.integral_add hint intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hI0 : 0 ≤ ∫ u in (t - ρ)..(t + ρ), D u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => hD0 u
    set I₁ := ∫ u in (t - ρ)..(t + ρ), D u with hI₁
    change D t ≤ C₀ * ∫ u in (t - ρ)..(t + ρ), (D u + C₀ * T ^ (-100 : ℝ)) at hloc
    rw [hsplit] at hloc
    have hb1 : D t ≤ C₁ * I₁ + 2 * C₁ ^ 2 := by
      have h1 : C₀ * I₁ ≤ C₁ * I₁ := mul_le_mul_of_nonneg_right (le_abs_self _) hI0
      have h2 : C₀ * (2 * ρ * (C₀ * T ^ (-100 : ℝ))) ≤ 2 * C₁ ^ 2 := by
        have : C₀ * (2 * ρ * (C₀ * T ^ (-100 : ℝ))) = 2 * C₀ ^ 2 * (ρ * T ^ (-100 : ℝ)) := by
          ring
        rw [this, hC₁, sq_abs]
        nlinarith [sq_nonneg C₀]
      nlinarith
    have hCS : I₁ ^ 2 ≤ 2 * ρ * ∫ u in (t - ρ)..(t + ρ), D u ^ 2 := by
      have := sq_intervalIntegral_le (by linarith : t - ρ ≤ t + ρ) hint
        ((hDc.pow 2).intervalIntegrable _ _)
      rw [show t + ρ - (t - ρ) = 2 * ρ by ring] at this
      exact this
    have hmono : ∫ u in (t - ρ)..(t + ρ), D u ^ 2 ≤ ∫ y in (a - 2 * ρ)..(a + 2 * ρ), D y ^ 2 := by
      have hat' := abs_le.mp hat
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun y => sq_nonneg (D y)) ((hDc.pow 2).intervalIntegrable _ _)
    have hsq : D t ^ 2 ≤ 2 * (C₁ * I₁) ^ 2 + 2 * (2 * C₁ ^ 2) ^ 2 := by
      nlinarith [hD0 t, sq_nonneg (C₁ * I₁ - 2 * C₁ ^ 2), mul_nonneg hC₁0 hI0]
    have h4 : (C₁ * I₁) ^ 2 ≤ C₁ ^ 2 * (2 * ρ * ∫ y in (a - 2 * ρ)..(a + 2 * ρ), D y ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_left hmono
        (by linarith))) (sq_nonneg _)
    nlinarith
  -- The lower bound on `W` gives `1 ≤ N^{-2σ} D(t)^2`.
  have hNs : 0 < (N : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos hN0 _
  have hone : ∀ t ∈ W, 1 ≤ (N : ℝ) ^ (-2 * σ) * D t ^ 2 := by
    intro t ht
    have h1 : (N : ℝ) ^ σ ≤ D t := hlarge t ht
    have h2 : ((N : ℝ) ^ σ) ^ 2 ≤ D t ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (N : ℝ) ^ (-2 * σ) * ((N : ℝ) ^ σ) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      convert Real.rpow_zero (N : ℝ) using 2
      push_cast
      ring
    calc (1 : ℝ) = (N : ℝ) ^ (-2 * σ) * ((N : ℝ) ^ σ) ^ 2 := h3.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hNs.le
  -- Sum over quadruples.
  set M₃ := ∑ n₁ ∈ S, ∑ n₂ ∈ S, ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 with hM₃
  set G : ℝ → ℝ := fun a => ∫ y in (a - 2 * ρ)..(a + 2 * ρ), D y ^ 2 with hG
  set Y : ℝ → ℝ := fun a => (N : ℝ) ^ (-2 * σ) * (4 * C₁ ^ 2 * ρ * G a + 8 * C₁ ^ 4) with hY
  have hY0 : ∀ a, 0 ≤ Y a := fun a => by
    have : 0 ≤ G a := intervalIntegral.integral_nonneg (by linarith) fun y _ => sq_nonneg _
    positivity
  have hinner : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∀ t₃ ∈ W,
      ∑ t₄ ∈ W, (if |t₁ + t₂ - t₃ - t₄| ≤ 1 then (1 : ℝ) else 0) ≤ 3 * Y (t₁ + t₂ - t₃) := by
    intro t₁ _ t₂ _ t₃ _
    calc ∑ t₄ ∈ W, (if |t₁ + t₂ - t₃ - t₄| ≤ 1 then (1 : ℝ) else 0)
        ≤ ∑ t₄ ∈ W, (if |t₁ + t₂ - t₃ - t₄| ≤ 1 then Y (t₁ + t₂ - t₃) else 0) := by
          refine Finset.sum_le_sum fun t₄ ht₄ => ?_
          split_ifs with hq
          · exact (hone t₄ ht₄).trans (mul_le_mul_of_nonneg_left
              (hpt t₄ (t₁ + t₂ - t₃) (by rwa [show t₁ + t₂ - t₃ - t₄ = t₁ + t₂ - t₃ - t₄ by ring]
                at hq)) hNs.le)
          · exact le_rfl
      _ = (W.filter fun t₄ => |t₁ + t₂ - t₃ - t₄| ≤ 1).card * Y (t₁ + t₂ - t₃) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * Y (t₁ + t₂ - t₃) := by
          refine mul_le_mul_of_nonneg_right ?_ (hY0 _)
          have := card_le_add_one_of_separated (W := W.filter fun t₄ => |t₁ + t₂ - t₃ - t₄| ≤ 1)
            (a := t₁ + t₂ - t₃ - 1) (L := 2) (by norm_num) (fun t ht => by
              have := (abs_le.mp (Finset.mem_filter.mp ht).2)
              exact ⟨by linarith, by linarith⟩)
            (fun s hs t ht hst =>
              hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hst)
          linarith
  have hGsum : ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, G (t₁ + t₂ - t₃) ≤ 4 * ρ * M₃ := by
    have hshift : ∀ a : ℝ, G a = ∫ s in (-(2 * ρ))..(2 * ρ), D (a + s) ^ 2 := fun a => by
      rw [intervalIntegral.integral_comp_add_left (fun y => D y ^ 2) a]
      simp only [hG]
      congr 1
    simp only [hshift]
    have hc : ∀ a : ℝ, Continuous fun s => D (a + s) ^ 2 :=
      fun a => (hDc.comp (continuous_const.add continuous_id)).pow 2
    have hswap : ∫ s in (-(2 * ρ))..(2 * ρ), ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
        D (t₁ + t₂ - t₃ + s) ^ 2 = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
        ∫ s in (-(2 * ρ))..(2 * ρ), D (t₁ + t₂ - t₃ + s) ^ 2 := by
      rw [intervalIntegral.integral_finsetSum fun t₁ _ => Continuous.intervalIntegrable
        (continuous_finsetSum _ fun t₂ _ => continuous_finsetSum _ fun t₃ _ =>
          hc (t₁ + t₂ - t₃)) _ _]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t₂ _ => Continuous.intervalIntegrable
        (continuous_finsetSum _ fun t₃ _ => hc (t₁ + t₂ - t₃)) _ _]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [intervalIntegral.integral_finsetSum fun t₃ _ =>
        (hc (t₁ + t₂ - t₃)).intervalIntegrable _ _]
    rw [← hswap]
    calc ∫ s in (-(2 * ρ))..(2 * ρ), ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, D (t₁ + t₂ - t₃ + s) ^ 2
        ≤ ∫ s in (-(2 * ρ))..(2 * ρ), M₃ := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const
            fun s _ => sum_norm_sq_shift_le hN hb W s
          exact Continuous.intervalIntegrable (continuous_finsetSum _ fun t₁ _ =>
            continuous_finsetSum _ fun t₂ _ => continuous_finsetSum _ fun t₃ _ =>
              hc (t₁ + t₂ - t₃)) _ _
      _ = 4 * ρ * M₃ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hE : (energy W : ℝ) = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, ∑ t₄ ∈ W,
      (if |t₁ + t₂ - t₃ - t₄| ≤ 1 then (1 : ℝ) else 0) := by
    rw [energy, Finset.natCast_card_filter]
    simp only [Finset.sum_product]
  have hcard3 : (W.card : ℝ) ^ 3 ≤ M₃ := card_pow_three_le W hN
  have hM₃ : 0 ≤ M₃ := by positivity
  set α : ℝ := 12 * C₁ ^ 2 * ρ * (N : ℝ) ^ (-2 * σ) with hα
  set β : ℝ := 24 * C₁ ^ 4 * (N : ℝ) ^ (-2 * σ) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hYe : ∀ a, 3 * Y a = α * G a + β := fun a => by simp only [hY, hα, hβ]; ring
  have hP : 0 ≤ (N : ℝ) ^ (-2 * σ) * M₃ := by positivity
  calc (energy W : ℝ) = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, ∑ t₄ ∈ W,
        (if |t₁ + t₂ - t₃ - t₄| ≤ 1 then (1 : ℝ) else 0) := hE
    _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, 3 * Y (t₁ + t₂ - t₃) :=
        Finset.sum_le_sum fun t₁ h₁ => Finset.sum_le_sum fun t₂ h₂ =>
          Finset.sum_le_sum fun t₃ h₃ => hinner t₁ h₁ t₂ h₂ t₃ h₃
    _ = α * (∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, G (t₁ + t₂ - t₃)) + β * (W.card : ℝ) ^ 3 := by
        simp only [hYe, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
        ring
    _ ≤ α * (4 * ρ * M₃) + β * M₃ :=
        add_le_add (mul_le_mul_of_nonneg_left hGsum hα0) (mul_le_mul_of_nonneg_left hcard3 hβ0)
    _ = (48 * C₁ ^ 2 * ρ ^ 2 + 24 * C₁ ^ 4) * ((N : ℝ) ^ (-2 * σ) * M₃) := by
        simp only [hα, hβ]; ring
    _ ≤ (48 * C₁ ^ 2 * T ^ η + 24 * C₁ ^ 4 * T ^ η) * ((N : ℝ) ^ (-2 * σ) * M₃) := by
        refine mul_le_mul_of_nonneg_right ?_ hP
        have h1 : 48 * C₁ ^ 2 * ρ ^ 2 ≤ 48 * C₁ ^ 2 * T ^ η :=
          mul_le_mul_of_nonneg_left hρ2 (by positivity)
        have h2 : 24 * C₁ ^ 4 ≤ 24 * C₁ ^ 4 * T ^ η := le_mul_of_one_le_right (by positivity) hTη
        linarith
    _ = (48 * C₁ ^ 2 + 24 * C₁ ^ 4) * T ^ η * (N : ℝ) ^ (-2 * σ) * M₃ := by ring

/-- **Energy controlled by a discrete third moment.** For every
$\eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T \ge N$, coefficients
$|b_n| \le 1$, real $\sigma$, and every $1$-separated finite set $W$ contained in an interval
of length $T$ on which $|\sum_{N \le n \le 2N} b_n n^{it}| \ge N^{\sigma}$,
$E(W) \le C T^{\eta} N^{-2\sigma} \sum_{N \le n_1, n_2 \le 2N} |R_W(n_1/n_2)|^3$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.4)][guth2024largevalues]. -/
public theorem energyCubicMomentBound : EnergyCubicMomentBound :=
  energyCubicMomentBound_of_localAverageBound localAverageBound

/-! ### The second moment of $R$ for $1$-separated sets -/

-- Points of a `1`-separated set whose integer parts agree modulo `⌈X⌉ + 1` are `X`-separated.
private theorem separated_filter_floor_emod {W : Finset ℝ} (hsep : Separated W 1) {X : ℝ}
    (j : ℤ) :
    Separated (W.filter fun t => ⌊t⌋ % ((⌈X⌉₊ + 1 : ℕ) : ℤ) = j) X := by
  intro s hs t ht hst
  obtain ⟨hsW, hsj⟩ := Finset.mem_filter.mp hs
  obtain ⟨htW, htj⟩ := Finset.mem_filter.mp ht
  set K : ℕ := ⌈X⌉₊ + 1 with hK
  have h1 := hsep s hsW t htW hst
  have hfl : ⌊s⌋ ≠ ⌊t⌋ := fun h => by
    have := Int.abs_sub_lt_one_of_floor_eq_floor h
    linarith
  have hdvd : (K : ℤ) ∣ ⌊t⌋ - ⌊s⌋ := Int.ModEq.dvd (hsj.trans htj.symm)
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hfl
    linarith
  have hKm : (K : ℝ) ≤ |((⌊t⌋ - ⌊s⌋ : ℤ) : ℝ)| := by
    rw [hm, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_nonneg (by positivity)]
    have : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm0
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈X⌉₊]
  have hXK : X ≤ (K : ℝ) - 1 := by
    rw [hK]; push_cast; linarith [Nat.le_ceil X]
  have fs1 := Int.floor_le s
  have fs2 := Int.lt_floor_add_one s
  have ft1 := Int.floor_le t
  have ft2 := Int.lt_floor_add_one t
  push_cast at hKm
  rcases le_or_gt 0 ((⌊t⌋ : ℝ) - ⌊s⌋) with h | h
  · rw [abs_of_nonneg h] at hKm
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_neg h] at hKm
    rw [abs_of_nonneg (by linarith)]
    linarith

-- The second moment bound transferred from `T^ε`-separated to `1`-separated sets.
private theorem exists_l2_bound_of_one_separated (h82 : ExpSumL2Bound) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T T₀ : ℝ) (W : Finset ℝ), 1 ≤ T →
      (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
      ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 2 ≤ C * T ^ ε * W.card := by
  obtain ⟨C, hC⟩ := h82 ε hε c hc
  refine ⟨3 * max C 1, by positivity, fun T T₀ W hT hW hsep => ?_⟩
  have hcc : c⁻¹ ≤ c := (inv_le_one_of_one_le₀ hc).trans hc
  set K : ℕ := ⌈T ^ ε⌉₊ + 1 with hK
  set cls : ℝ → ℤ := fun t => ⌊t⌋ % (K : ℤ) with hcls
  set J : Finset ℤ := Finset.Ico 0 (K : ℤ) with hJ
  have hKpos : (0 : ℤ) < K := by positivity
  have hmaps : ∀ t ∈ W, cls t ∈ J := fun t _ =>
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hKpos.ne', Int.emod_lt_of_pos _ hKpos⟩
  have hJcard : (J.card : ℝ) = K := by
    rw [hJ, Int.card_Ico, sub_zero, Int.toNat_natCast]
  have hsplit : ∀ v, expSum W v = ∑ j ∈ J, expSum (W.filter fun t => cls t = j) v := fun v =>
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hpt : ∀ v, ‖expSum W v‖ ^ 2 ≤ K * ∑ j ∈ J, ‖expSum (W.filter fun t => cls t = j) v‖ ^ 2 := by
    intro v
    rw [hsplit v, ← hJcard]
    calc ‖∑ j ∈ J, expSum (W.filter fun t => cls t = j) v‖ ^ 2
        ≤ (∑ j ∈ J, ‖expSum (W.filter fun t => cls t = j) v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hii : ∀ j : ℤ, IntervalIntegrable (fun v => ‖expSum (W.filter fun t => cls t = j) v‖ ^ 2)
      volume c⁻¹ c := fun j => intervalIntegrable_norm_expSum_pow _ 2 _ _
  have hpiece : ∀ j ∈ J, ∫ v in c⁻¹..c, ‖expSum (W.filter fun t => cls t = j) v‖ ^ 2 ≤
      max C 1 * (W.filter fun t => cls t = j).card := by
    intro j _
    refine (hC T T₀ _ hT (fun t ht => hW t (Finset.mem_filter.mp ht).1)
      (separated_filter_floor_emod hsep j)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hKle : (K : ℝ) ≤ 3 * T ^ ε := by
    have h1 : (1 : ℝ) ≤ T ^ ε := Real.one_le_rpow hT hε.le
    have h2 : (⌈T ^ ε⌉₊ : ℝ) < T ^ ε + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hK]; push_cast; linarith
  calc ∫ v in c⁻¹..c, ‖expSum W v‖ ^ 2
      ≤ ∫ v in c⁻¹..c, (K : ℝ) * ∑ j ∈ J, ‖expSum (W.filter fun t => cls t = j) v‖ ^ 2 :=
        intervalIntegral.integral_mono_on hcc (intervalIntegrable_norm_expSum_pow W 2 _ _)
          (by simpa only [Finset.sum_apply] using
            (IntervalIntegrable.sum J fun j _ => hii j).const_mul (K : ℝ)) fun v _ => hpt v
    _ = K * ∑ j ∈ J, ∫ v in c⁻¹..c, ‖expSum (W.filter fun t => cls t = j) v‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun j _ => hii j]
    _ ≤ K * ∑ j ∈ J, max C 1 * (W.filter fun t => cls t = j).card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece) (Nat.cast_nonneg _)
    _ = K * (max C 1 * W.card) := by
        rw [← Finset.mul_sum]
        congr 2
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ 3 * T ^ ε * (max C 1 * W.card) :=
        mul_le_mul_of_nonneg_right hKle (by positivity)
    _ = 3 * max C 1 * T ^ ε * W.card := by ring

/-! ### Spacing of fractions with a given gcd -/

-- Two fractions `n₁/n₂`, `m₁/m₂` with equal value and equal gcd have equal numerators and
-- denominators.
private theorem eq_of_div_eq_of_gcd_eq {n₁ n₂ m₁ m₂ : ℕ} (hn₂ : 0 < n₂) (hm₂ : 0 < m₂)
    (hg : Nat.gcd n₁ n₂ = Nat.gcd m₁ m₂) (h : (n₁ : ℝ) / n₂ = m₁ / m₂) :
    n₁ = m₁ ∧ n₂ = m₂ := by
  have hn₂' : (n₂ : ℝ) ≠ 0 := by positivity
  have hm₂' : (m₂ : ℝ) ≠ 0 := by positivity
  have hcross : n₁ * m₂ = m₁ * n₂ := by
    rw [div_eq_div_iff hn₂' hm₂'] at h
    exact_mod_cast h
  have h1 : Nat.gcd (n₁ * m₂) (n₂ * m₂) = Nat.gcd n₁ n₂ * m₂ := Nat.gcd_mul_right _ _ _
  have h2 : Nat.gcd (m₁ * n₂) (m₂ * n₂) = Nat.gcd m₁ m₂ * n₂ := Nat.gcd_mul_right _ _ _
  rw [hcross, mul_comm n₂ m₂, h2, ← hg] at h1
  have hpos : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_right _ hn₂
  have hden : n₂ = m₂ := Nat.eq_of_mul_eq_mul_left hpos h1
  subst hden
  exact ⟨Nat.eq_of_mul_eq_mul_right hn₂ hcross, rfl⟩

-- Distinct fractions with denominators at most `B` and the same gcd `d` are `d²/B²`-separated.
private theorem le_abs_div_sub_div {n₁ n₂ m₁ m₂ : ℕ} {B : ℝ} (hn₂ : 0 < n₂) (hm₂ : 0 < m₂)
    (hnB : (n₂ : ℝ) ≤ B) (hmB : (m₂ : ℝ) ≤ B) (hg : Nat.gcd n₁ n₂ = Nat.gcd m₁ m₂)
    (hne : (n₁, n₂) ≠ (m₁, m₂)) :
    (Nat.gcd n₁ n₂ : ℝ) ^ 2 / B ^ 2 ≤ |(n₁ : ℝ) / n₂ - m₁ / m₂| := by
  set d := Nat.gcd n₁ n₂ with hd
  have hdiv : (n₁ : ℝ) / n₂ ≠ m₁ / m₂ := fun h => by
    obtain ⟨h1, h2⟩ := eq_of_div_eq_of_gcd_eq hn₂ hm₂ hg h
    exact hne (by rw [h1, h2])
  have hn₂' : (0 : ℝ) < n₂ := by exact_mod_cast hn₂
  have hm₂' : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  have hcross : ((n₁ * m₂ : ℕ) : ℤ) - ((m₁ * n₂ : ℕ) : ℤ) ≠ 0 := by
    intro h
    apply hdiv
    rw [div_eq_div_iff hn₂'.ne' hm₂'.ne']
    have : ((n₁ * m₂ : ℕ) : ℤ) = ((m₁ * n₂ : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  have hdvd1 : d * d ∣ n₁ * m₂ :=
    Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (hg ▸ Nat.gcd_dvd_right m₁ m₂)
  have hdvd2 : d * d ∣ m₁ * n₂ :=
    Nat.mul_dvd_mul (hg ▸ Nat.gcd_dvd_left m₁ m₂) (Nat.gcd_dvd_right _ _)
  have hdvd : ((d * d : ℕ) : ℤ) ∣ |((n₁ * m₂ : ℕ) : ℤ) - ((m₁ * n₂ : ℕ) : ℤ)| :=
    (dvd_abs _ _).mpr (dvd_sub (Int.natCast_dvd_natCast.mpr hdvd1)
      (Int.natCast_dvd_natCast.mpr hdvd2))
  have hle : ((d * d : ℕ) : ℤ) ≤ |((n₁ * m₂ : ℕ) : ℤ) - ((m₁ * n₂ : ℕ) : ℤ)| :=
    Int.le_of_dvd (abs_pos.mpr hcross) hdvd
  have hle' : (d : ℝ) ^ 2 ≤ |(n₁ : ℝ) * m₂ - m₁ * n₂| := by
    have := (Int.cast_le (R := ℝ)).mpr hle
    push_cast at this
    nlinarith [this]
  have hB : (0 : ℝ) < B := hn₂'.trans_le hnB
  rw [div_sub_div _ _ hn₂'.ne' hm₂'.ne', abs_div, abs_of_pos (mul_pos hn₂' hm₂'),
    div_le_div_iff₀ (by positivity) (mul_pos hn₂' hm₂')]
  have hnm : (n₂ : ℝ) * m₂ ≤ B ^ 2 := by nlinarith
  calc (d : ℝ) ^ 2 * (n₂ * m₂) ≤ |(n₁ : ℝ) * m₂ - n₂ * m₁| * B ^ 2 := by
        rw [show (n₂ : ℝ) * m₁ = m₁ * n₂ by ring]
        exact mul_le_mul hle' hnm (by positivity) (abs_nonneg _)
    _ = _ := rfl

-- Pairs `(n₁, n₂) ∈ [N, 2N]²` with `gcd = d` whose fraction lies in a window of length `2h`.
private theorem card_gcd_window_le {N : ℕ} (hN : 1 ≤ N) {d : ℕ} (hd : 1 ≤ d) {h y : ℝ}
    (hh : 0 ≤ h) :
    ((((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).filter fun p : ℕ × ℕ =>
      Nat.gcd p.1 p.2 = d ∧ (p.1 : ℝ) / p.2 ∈ Set.Icc (y - h) (y + h)).card : ℝ) ≤
      8 * h * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + 1 := by
  set Q := ((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).filter fun p : ℕ × ℕ =>
    Nat.gcd p.1 p.2 = d ∧ (p.1 : ℝ) / p.2 ∈ Set.Icc (y - h) (y + h) with hQ
  set f : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) / p.2 with hf
  have hmem : ∀ p ∈ Q, (N ≤ p.1 ∧ p.1 ≤ 2 * N) ∧ (N ≤ p.2 ∧ p.2 ≤ 2 * N) ∧
      Nat.gcd p.1 p.2 = d ∧ f p ∈ Set.Icc (y - h) (y + h) := by
    intro p hp
    simp only [hQ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hinj : Set.InjOn f Q := by
    intro p hp q hq hpq
    obtain ⟨-, hp2, hpd, -⟩ := hmem p hp
    obtain ⟨-, hq2, hqd, -⟩ := hmem q hq
    obtain ⟨h1, h2⟩ := eq_of_div_eq_of_gcd_eq (by omega) (by omega) (hpd.trans hqd.symm) hpq
    exact Prod.ext h1 h2
  rw [← Finset.card_image_of_injOn hinj]
  have hsep : Separated (Q.image f) ((d : ℝ) ^ 2 / (2 * N : ℝ) ^ 2) := by
    intro s hs t ht hst
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨-, hp2, hpd, -⟩ := hmem p hp
    obtain ⟨-, hq2, hqd, -⟩ := hmem q hq
    have hne : (p.1, p.2) ≠ (q.1, q.2) := fun h =>
      hst (by rw [Prod.mk.eta, Prod.mk.eta] at h; rw [h])
    have := le_abs_div_sub_div (B := 2 * N) (by omega) (by omega)
      (by exact_mod_cast hp2.2) (by exact_mod_cast hq2.2) (hpd.trans hqd.symm) hne
    rwa [hpd] at this
  have hsub : ∀ s ∈ Q.image f, s ∈ Set.Icc (y - h) (y - h + 2 * h) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨-, -, -, h1, h2⟩ := hmem p hp
    exact ⟨h1, by linarith⟩
  have := card_le_of_separated (by positivity) (by linarith : y - h ≤ y - h + 2 * h)
    (fun s hs => hsub s hs) hsep
  rw [show y - h + 2 * h - (y - h) = 2 * h by ring] at this
  calc ((Q.image f).card : ℝ) ≤ 2 * h / ((d : ℝ) ^ 2 / (2 * N : ℝ) ^ 2) + 1 := this
    _ = 8 * h * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + 1 := by field_simp; ring

-- `∑_{d ≤ m} 1/d² ≤ 2`.
private theorem sum_Icc_inv_sq_le (m : ℕ) : ∑ d ∈ Finset.Icc 1 m, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h : Finset.Icc 1 m = Finset.Ioo 0 (m + 1) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [h]
  have := sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1)
  norm_num at this ⊢
  exact this

-- Pairs with `gcd ≤ D` whose fraction lies in a window of length `2h`.
private theorem card_window_le {N : ℕ} (hN : 1 ≤ N) {D h y : ℝ} (hD : 1 ≤ D) (hh : 0 ≤ h) :
    ((((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).filter fun p : ℕ × ℕ =>
      (Nat.gcd p.1 p.2 : ℝ) ≤ D ∧ (p.1 : ℝ) / p.2 ∈ Set.Icc (y - h) (y + h)).card : ℝ) ≤
      16 * h * (N : ℝ) ^ 2 + D := by
  set P := ((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).filter fun p : ℕ × ℕ =>
      (Nat.gcd p.1 p.2 : ℝ) ≤ D ∧ (p.1 : ℝ) / p.2 ∈ Set.Icc (y - h) (y + h) with hP
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) P (Finset.Icc 1 ⌊D⌋₊) := by
    intro p hp
    simp only [hP, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Finset.mem_Icc] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨Nat.gcd_pos_of_pos_right _ (by omega), Nat.le_floor hp.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, ((P.filter fun p => Nat.gcd p.1 p.2 = d).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, (8 * h * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        refine le_trans ?_ (card_gcd_window_le hN (Finset.mem_Icc.mp hd).1 (y := y) hh)
        refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
        simp only [hP, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1.1, hp.2, hp.1.2.2⟩
    _ = 8 * h * (N : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, ((d : ℝ) ^ 2)⁻¹ + ⌊D⌋₊ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
        simp [div_eq_mul_inv]
    _ ≤ 8 * h * (N : ℝ) ^ 2 * 2 + D := by
        gcongr
        · exact sum_Icc_inv_sq_le _
        · exact Nat.floor_le (by linarith)
    _ = 16 * h * (N : ℝ) ^ 2 + D := by ring

/-! ### Integral inequalities -/

-- Summing integrals over windows of length `2h` centered at points `x p`, at most `K` of which
-- contain any given point.
private theorem sum_window_integral_le {ι : Type*} (P : Finset ι) (x : ι → ℝ) {g : ℝ → ℝ}
    {a b h K : ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgi : IntervalIntegrable g volume a b) (hab : a ≤ b)
    (hh : 0 ≤ h) (hx : ∀ p ∈ P, a ≤ x p - h ∧ x p + h ≤ b)
    (hK : ∀ y, ((P.filter fun p => x p ∈ Set.Icc (y - h) (y + h)).card : ℝ) ≤ K) :
    ∑ p ∈ P, ∫ y in (x p - h)..(x p + h), g y ≤ K * ∫ y in a..b, g y := by
  have hgI : IntegrableOn g (Set.Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hgi
  have hstep : ∀ p ∈ P, ∫ y in (x p - h)..(x p + h), g y =
      ∫ y in Set.Ioc a b, (Set.Ioc (x p - h) (x p + h)).indicator g y := by
    intro p hp
    obtain ⟨h1, h2⟩ := hx p hp
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc h1 h2)]
  have hint : ∀ p ∈ P, IntegrableOn ((Set.Ioc (x p - h) (x p + h)).indicator g) (Set.Ioc a b) :=
    fun p _ => hgI.indicator measurableSet_Ioc
  rw [Finset.sum_congr rfl hstep, ← integral_finsetSum P hint, intervalIntegral.integral_of_le hab,
    ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum P hint) (hgI.const_mul K) measurableSet_Ioc
    fun y _ => ?_
  have hsum : ∑ p ∈ P, (Set.Ioc (x p - h) (x p + h)).indicator g y =
      ((P.filter fun p => y ∈ Set.Ioc (x p - h) (x p + h)).card : ℝ) * g y := by
    simp only [Set.indicator_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (hK y)) (hg0 y)
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
  simp only [Finset.mem_filter, Set.mem_Ioc, Set.mem_Icc] at hp ⊢
  exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩

-- Hölder on an interval: `(∫ f)³ ≤ (b - a)² ∫ f³` for `f ≥ 0`.
private theorem cube_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf0 : ∀ x, 0 ≤ f x) (hf : IntervalIntegrable f volume a b)
    (hf3 : IntervalIntegrable (fun x => f x ^ 3) volume a b) :
    (∫ x in a..b, f x) ^ 3 ≤ (b - a) ^ 2 * ∫ x in a..b, f x ^ 3 := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hba : 0 < b - a := by linarith
  set J := ∫ x in a..b, f x with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab fun x _ => hf0 x
  set m := J / (b - a) with hm
  have hm0 : 0 ≤ m := div_nonneg hJ0 hba.le
  have hle : ∫ x in a..b, (3 * m ^ 2 * f x - 2 * m ^ 3) ≤ ∫ x in a..b, f x ^ 3 :=
    intervalIntegral.integral_mono_on hab ((hf.const_mul _).sub intervalIntegrable_const) hf3
      fun x _ => by nlinarith [mul_nonneg (sq_nonneg (f x - m)) (add_nonneg (hf0 x)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm0))]
  rw [intervalIntegral.integral_sub (hf.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
  have e : 3 * m ^ 2 * J - (b - a) * (2 * m ^ 3) = J ^ 3 / (b - a) ^ 2 := by
    rw [hm]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hle
  linarith

-- `∫ f³ ≤ (∫ f²)^{1/2} (∫ f⁴)^{1/2}`, in the form needed below.
private theorem integral_cube_le {f : ℝ → ℝ} {a b A E : ℝ} (hab : a ≤ b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (hf3 : IntervalIntegrable (fun x => f x ^ 3) volume a b)
    (hf4 : IntervalIntegrable (fun x => f x ^ 4) volume a b) (hA : 0 < A) (hE : 0 < E)
    (h2 : ∫ x in a..b, f x ^ 2 ≤ A) (h4 : ∫ x in a..b, f x ^ 4 ≤ E) :
    ∫ x in a..b, f x ^ 3 ≤ Real.sqrt A * Real.sqrt E := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  set l := Real.sqrt E / Real.sqrt A with hl
  have hl0 : 0 < l := div_pos hsE hsA
  have hpt : ∀ x, f x ^ 3 ≤ (l * f x ^ 2 + f x ^ 4 / l) / 2 := fun x => by
    have : (l * f x ^ 2 + f x ^ 4 / l) / 2 - f x ^ 3 = f x ^ 2 * (f x - l) ^ 2 / (2 * l) := by
      field_simp; ring
    have h0 : 0 ≤ f x ^ 2 * (f x - l) ^ 2 / (2 * l) := by positivity
    linarith
  calc ∫ x in a..b, f x ^ 3 ≤ ∫ x in a..b, (l * f x ^ 2 + f x ^ 4 / l) / 2 :=
        intervalIntegral.integral_mono_on hab hf3
          (((hf2.const_mul l).add (hf4.div_const l)).div_const 2) fun x _ => hpt x
    _ = (l * (∫ x in a..b, f x ^ 2) + (∫ x in a..b, f x ^ 4) / l) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hf2.const_mul l)
          (hf4.div_const l), intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    _ ≤ (l * A + E / l) / 2 := by gcongr
    _ = Real.sqrt A * Real.sqrt E := by
        rw [hl]
        have hA' : A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA.le).symm
        have hE' : E = Real.sqrt E ^ 2 := (Real.sq_sqrt hE.le).symm
        rw [hA', hE']
        field_simp
        rw [Real.sqrt_sq hsA.le, Real.sqrt_sq hsE.le]
        ring

/-! ### Lemma 11.8 -/

-- `E(W) ≥ |W|`, from the quadruples `(t, t, t, t)`.
private theorem card_le_energy (W : Finset ℝ) : (W.card : ℝ) ≤ energy W := by
  have : W.card ≤ energy W := by
    unfold energy
    refine Finset.card_le_card_of_injOn (fun t => (t, t, t, t)) (fun t ht => ?_)
      (fun s _ t _ h => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product]
      exact ⟨⟨ht, ht, ht, ht⟩, by norm_num⟩
    · simpa using congrArg Prod.fst h
  exact_mod_cast this

-- `(x + y)³ ≤ 4 (x³ + y³)` for `x, y ≥ 0`.
private theorem add_pow_three_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]

private theorem card_product_Icc_le {N : ℕ} :
    (((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).card : ℝ) ≤ 4 * (N : ℝ) ^ 2 + 4 := by
  rw [Finset.card_product, Nat.card_Icc]
  push_cast [show 2 * N + 1 - N = N + 1 by omega]
  nlinarith [sq_nonneg ((N : ℝ) - 1)]

-- The cube of the local average bound: `|R(v)|³ ≤ 16 c³ T τ² ∫_{v-h}^{v+h} |R|³ + 4 c³` for
-- `h = τ / T`.
private theorem norm_expSum_cube_le {W : Finset ℝ} {T τ c v : ℝ} (hT : 1 ≤ T) (hτ : 0 ≤ τ)
    (hc : 0 ≤ c) (hloc : ‖expSum W v‖ ≤
      c * T * (∫ v' in (v - τ / T)..(v + τ / T), ‖expSum W v'‖) + c * T ^ (-100 : ℝ)) :
    ‖expSum W v‖ ^ 3 ≤
      16 * c ^ 3 * T * τ ^ 2 * (∫ v' in (v - τ / T)..(v + τ / T), ‖expSum W v'‖ ^ 3) +
        4 * c ^ 3 := by
  have hT0 : 0 < T := by linarith
  set h := τ / T with hh
  have hh0 : 0 ≤ h := by positivity
  set J := ∫ v' in (v - h)..(v + h), ‖expSum W v'‖ with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) fun v _ => norm_nonneg _
  have hTn : 0 ≤ T ^ (-100 : ℝ) := by positivity
  have hTn1 : T ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have h2 : ‖expSum W v‖ ^ 3 ≤ 4 * ((c * T * J) ^ 3 + (c * T ^ (-100 : ℝ)) ^ 3) :=
    (pow_le_pow_left₀ (norm_nonneg _) hloc 3).trans (add_pow_three_le (by positivity)
      (by positivity))
  have h3 : J ^ 3 ≤ (2 * h) ^ 2 * ∫ v' in (v - h)..(v + h), ‖expSum W v'‖ ^ 3 := by
    have := cube_intervalIntegral_le (by linarith : v - h ≤ v + h)
      (fun v => norm_nonneg (expSum W v))
      (by simpa using intervalIntegrable_norm_expSum_pow W 1 (v - h) (v + h))
      (intervalIntegrable_norm_expSum_pow W 3 (v - h) (v + h))
    rwa [show v + h - (v - h) = 2 * h by ring] at this
  have h4 : (c * T ^ (-100 : ℝ)) ^ 3 ≤ c ^ 3 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hTn hTn1)
  have h5 : (c * T * J) ^ 3 ≤
      4 * c ^ 3 * T * τ ^ 2 * ∫ v' in (v - h)..(v + h), ‖expSum W v'‖ ^ 3 := by
    have e : 4 * c ^ 3 * T * τ ^ 2 = (c * T) ^ 3 * (2 * h) ^ 2 := by
      rw [hh]; field_simp; ring
    rw [mul_pow, e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

-- The small gcd sum for `T ≥ 16`, from the pointwise bound and the second and fourth moments.
private theorem sum_cube_le_of_large {N : ℕ} (hN : 1 ≤ N) {T D η η' c C₂ c₄ : ℝ}
    {W : Finset ℝ} (hT16 : 16 ≤ T) (hD : 1 ≤ D) (hη' : 0 < η') (hη'1 : η' ≤ 1 / 2)
    (hη'η : 4 * η' ≤ η) (hc : 0 ≤ c) (hC₂ : 0 < C₂) (hc₄ : 0 < c₄) (hWne : W.Nonempty)
    (hloc : ∀ v ∈ Set.Icc (2⁻¹ : ℝ) 2, ‖expSum W v‖ ≤
      c * T * (∫ v' in (v - T ^ η' / T)..(v + T ^ η' / T), ‖expSum W v'‖) +
        c * T ^ (-100 : ℝ))
    (hL2 : ∫ v in (4⁻¹ : ℝ)..4, ‖expSum W v‖ ^ 2 ≤ C₂ * T ^ η' * W.card)
    (hL4 : ∫ v in (4⁻¹ : ℝ)..4, ‖expSum W v‖ ^ 4 ≤ c₄ * T ^ η' * energy W) :
    ∑ p ∈ (Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N)),
      (if (Nat.gcd p.1 p.2 : ℝ) ≤ D then ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3 else 0) ≤
      (256 * c ^ 3 * Real.sqrt (C₂ * c₄) + 32 * c ^ 3) * T ^ η * (D * T + (N : ℝ) ^ 2) *
        (Real.sqrt W.card * Real.sqrt (energy W)) := by
  set S := Finset.Icc N (2 * N) with hS
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT (by linarith)
  set X : ℝ := Real.sqrt W.card * Real.sqrt (energy W) with hX
  have hcard1 : (1 : ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr hWne
  have hEW := card_le_energy W
  have hX1 : 1 ≤ X := by
    rw [hX]
    calc (1 : ℝ) ≤ W.card := hcard1
      _ = Real.sqrt W.card * Real.sqrt W.card := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt W.card * Real.sqrt (energy W) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEW) (Real.sqrt_nonneg _)
  set τ : ℝ := T ^ η' with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hT hη'.le
  have hτ4 : τ ^ 4 ≤ T ^ η := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have hτT : 4 * τ ≤ T := by
    have h1 : τ ≤ Real.sqrt T := by
      rw [hτ, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hT hη'1
    have h2 : 4 ≤ Real.sqrt T := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT16
    have h3 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
    nlinarith
  set h : ℝ := τ / T with hh
  have hh0 : 0 ≤ h := by positivity
  have hh4 : h ≤ 1 / 4 := by rw [hh, div_le_iff₀ hT0]; linarith
  have hTh : T * h = τ := by rw [hh]; field_simp
  set P := (S ×ˢ S).filter fun p : ℕ × ℕ => (Nat.gcd p.1 p.2 : ℝ) ≤ D with hP
  set x : ℕ × ℕ → ℝ := fun p => (p.1 : ℝ) / p.2 with hx
  set g : ℝ → ℝ := fun v => ‖expSum W v‖ ^ 3 with hg
  have hxmem : ∀ p ∈ S ×ˢ S, x p ∈ Set.Icc (2⁻¹ : ℝ) 2 := by
    intro p hp
    simp only [hS, Finset.mem_product, Finset.mem_Icc] at hp
    have h1 : (N : ℝ) ≤ p.1 := by exact_mod_cast hp.1.1
    have h2 : (p.1 : ℝ) ≤ 2 * N := by exact_mod_cast hp.1.2
    have h3 : (N : ℝ) ≤ p.2 := by exact_mod_cast hp.2.1
    have h4 : (p.2 : ℝ) ≤ 2 * N := by exact_mod_cast hp.2.2
    have h5 : (0 : ℝ) < p.2 := by linarith
    simp only [hx]
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) h5]; linarith
    · rw [div_le_iff₀ h5]; linarith
  have hpt : ∀ p ∈ S ×ˢ S, g (x p) ≤
      16 * c ^ 3 * T * τ ^ 2 * (∫ v in (x p - h)..(x p + h), g v) + 4 * c ^ 3 :=
    fun p hp => norm_expSum_cube_le hT (by positivity) hc (hloc (x p) (hxmem p hp))
  have hgI : ∀ k : ℕ, IntervalIntegrable (fun v => ‖expSum W v‖ ^ k) volume 4⁻¹ 4 :=
    fun k => intervalIntegrable_norm_expSum_pow W k _ _
  have hwin : ∑ p ∈ P, ∫ v in (x p - h)..(x p + h), g v ≤
      (16 * h * (N : ℝ) ^ 2 + D) * ∫ v in (4⁻¹ : ℝ)..4, g v := by
    refine sum_window_integral_le P x (fun v => by positivity) (hgI 3) (by norm_num) hh0
      (fun p hp => ?_) (fun y => ?_)
    · have := hxmem p (Finset.mem_filter.mp hp).1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [hP, Finset.filter_filter]
      exact card_window_le hN hD hh0
  have hA : 0 < C₂ * τ * W.card := by positivity
  have hE : 0 < c₄ * τ * energy W := by
    have : (0 : ℝ) < energy W := lt_of_lt_of_le (by linarith) hEW
    positivity
  have hL3 : ∫ v in (4⁻¹ : ℝ)..4, g v ≤ Real.sqrt (C₂ * c₄) * τ * X := by
    refine (integral_cube_le (by norm_num) (hgI 2) (hgI 3) (hgI 4) hA hE hL2 hL4).trans
      (le_of_eq ?_)
    rw [hX, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hC₂.le]
    have hτs : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt (by positivity)
    calc Real.sqrt C₂ * Real.sqrt τ * Real.sqrt W.card * (Real.sqrt c₄ * Real.sqrt τ *
          Real.sqrt (energy W))
        = Real.sqrt C₂ * Real.sqrt c₄ * (Real.sqrt τ * Real.sqrt τ) * (Real.sqrt W.card *
          Real.sqrt (energy W)) := by ring
      _ = _ := by rw [hτs]
  have hPcard : (P.card : ℝ) ≤ 8 * (N : ℝ) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr (Finset.card_filter_le (S ×ˢ S)
      fun p : ℕ × ℕ => (Nat.gcd p.1 p.2 : ℝ) ≤ D)
    have h2 := card_product_Icc_le (N := N)
    nlinarith
  set s := Real.sqrt (C₂ * c₄) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set Q : ℝ := T ^ η * (D * T + (N : ℝ) ^ 2) * X with hQ
  have hDT0 : 0 ≤ D * T := by positivity
  have hQN : (N : ℝ) ^ 2 ≤ Q := by
    calc (N : ℝ) ^ 2 ≤ 1 * (D * T + (N : ℝ) ^ 2) * 1 := by linarith
      _ ≤ T ^ η * (D * T + (N : ℝ) ^ 2) * X := by gcongr
  have hmain : τ ^ 3 * (16 * τ * (N : ℝ) ^ 2 + D * T) ≤
      16 * (T ^ η * (D * T + (N : ℝ) ^ 2)) := by
    have h3 : τ ^ 3 ≤ τ ^ 4 := pow_le_pow_right₀ hτ1 (by norm_num)
    have a : τ ^ 4 * (N : ℝ) ^ 2 ≤ T ^ η * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hτ4 (sq_nonneg _)
    have b : τ ^ 3 * (D * T) ≤ T ^ η * (D * T) :=
      mul_le_mul_of_nonneg_right (h3.trans hτ4) hDT0
    have c0 : 0 ≤ T ^ η * (D * T) := by positivity
    have e1 : τ ^ 3 * (16 * τ * (N : ℝ) ^ 2 + D * T) =
        16 * (τ ^ 4 * (N : ℝ) ^ 2) + τ ^ 3 * (D * T) := by ring
    have e2 : 16 * (T ^ η * (D * T + (N : ℝ) ^ 2)) =
        16 * (T ^ η * (D * T)) + 16 * (T ^ η * (N : ℝ) ^ 2) := by ring
    rw [e1, e2]
    linarith
  have hint0 : 0 ≤ ∫ v in (4⁻¹ : ℝ)..4, g v :=
    intervalIntegral.integral_nonneg (by norm_num) fun v _ => by positivity
  have hsum : ∑ p ∈ P, ∫ v in (x p - h)..(x p + h), g v ≤
      (16 * h * (N : ℝ) ^ 2 + D) * (s * τ * X) :=
    hwin.trans (mul_le_mul_of_nonneg_left hL3 (by positivity))
  calc ∑ p ∈ S ×ˢ S, (if (Nat.gcd p.1 p.2 : ℝ) ≤ D then ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3
        else 0) = ∑ p ∈ P, g (x p) := by
        rw [hP, Finset.sum_filter]
    _ ≤ ∑ p ∈ P, (16 * c ^ 3 * T * τ ^ 2 * (∫ v in (x p - h)..(x p + h), g v) +
          4 * c ^ 3) :=
        Finset.sum_le_sum fun p hp => hpt p (Finset.mem_filter.mp hp).1
    _ = 16 * c ^ 3 * T * τ ^ 2 * (∑ p ∈ P, ∫ v in (x p - h)..(x p + h), g v) +
          P.card * (4 * c ^ 3) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * c ^ 3 * T * τ ^ 2 * ((16 * h * (N : ℝ) ^ 2 + D) * (s * τ * X)) +
          8 * (N : ℝ) ^ 2 * (4 * c ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
          (mul_le_mul_of_nonneg_right hPcard (by positivity))
    _ = 16 * c ^ 3 * s * X * (τ ^ 3 * (16 * (T * h) * (N : ℝ) ^ 2 + D * T)) +
          32 * c ^ 3 * (N : ℝ) ^ 2 := by ring
    _ = 16 * c ^ 3 * s * X * (τ ^ 3 * (16 * τ * (N : ℝ) ^ 2 + D * T)) +
          32 * c ^ 3 * (N : ℝ) ^ 2 := by rw [hTh]
    _ ≤ 16 * c ^ 3 * s * X * (16 * (T ^ η * (D * T + (N : ℝ) ^ 2))) + 32 * c ^ 3 * Q :=
        add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity))
          (mul_le_mul_of_nonneg_left hQN (by positivity))
    _ = (256 * c ^ 3 * s + 32 * c ^ 3) * T ^ η * (D * T + (N : ℝ) ^ 2) * X := by
        rw [hQ]; ring

-- The trivial bound for the small gcd sum when `T < 16`.
private theorem sum_cube_le_of_small {N : ℕ} (hN : 1 ≤ N) {T T₀ D : ℝ} {W : Finset ℝ}
    (hT : 1 ≤ T) (hT16 : T < 16) (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T))
    (hsep : Separated W 1) :
    ∑ p ∈ (Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N)),
      (if (Nat.gcd p.1 p.2 : ℝ) ≤ D then ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3 else 0) ≤
      2312 * (N : ℝ) ^ 2 * (Real.sqrt W.card * Real.sqrt (energy W)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcardT := card_le_add_one_of_separated (by linarith) hW hsep
  have hW17 : (W.card : ℝ) ≤ 17 := by linarith
  have hEW := card_le_energy W
  have hXW : (W.card : ℝ) ≤ Real.sqrt W.card * Real.sqrt (energy W) :=
    calc (W.card : ℝ) = Real.sqrt W.card * Real.sqrt W.card :=
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt W.card * Real.sqrt (energy W) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEW) (Real.sqrt_nonneg _)
  have hSN := card_product_Icc_le (N := N)
  have hSN' : (((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).card : ℝ) ≤
      8 * (N : ℝ) ^ 2 := by nlinarith
  have h1 : (W.card : ℝ) ^ 2 ≤ 289 := by nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
  have h3 : (W.card : ℝ) ^ 3 ≤ 289 * (Real.sqrt W.card * Real.sqrt (energy W)) :=
    calc (W.card : ℝ) ^ 3 = (W.card : ℝ) ^ 2 * (W.card : ℝ) := by ring
      _ ≤ 289 * (W.card : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by linarith
  calc ∑ p ∈ (Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N)),
        (if (Nat.gcd p.1 p.2 : ℝ) ≤ D then ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3 else 0)
      ≤ ∑ p ∈ (Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N)), (W.card : ℝ) ^ 3 := by
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs
        · exact pow_le_pow_left₀ (norm_nonneg _) (norm_expSum_le_card W _) 3
        · positivity
    _ = ((Finset.Icc N (2 * N)) ×ˢ (Finset.Icc N (2 * N))).card * (W.card : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * (N : ℝ) ^ 2 * (289 * (Real.sqrt W.card * Real.sqrt (energy W))) :=
        mul_le_mul hSN' h3 (by positivity) (by positivity)
    _ = 2312 * (N : ℝ) ^ 2 * (Real.sqrt W.card * Real.sqrt (energy W)) := by ring

/-- **Small gcd terms.** Assume the second and fourth moment bounds
for $R$ (Lemmas 8.2 and 8.3). For every $\eta > 0$ there is $C$ such that for
natural $N \ge 1$, reals $T \ge N$ and $D \ge 1$, and every $1$-separated finite set $W$
contained in an interval of length $T$,
$$\sum_{N \le n_1, n_2 \le 2N,\ \gcd(n_1, n_2) \le D} |R_W(n_1/n_2)|^3
\le C T^{\eta} (DT + N^2) |W|^{1/2} E(W)^{1/2}.$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.8)][guth2024largevalues]. -/
public theorem smallGcdBound_of_expSumMomentBounds (h82 : ExpSumL2Bound) (h83 : ExpSumL4Bound) :
    SmallGcdBound := by
  intro η hη
  set η' : ℝ := min (η / 4) (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'η : 4 * η' ≤ η := by have := min_le_left (η / 4) (1 / 2); linarith
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C₇, hC₇⟩ := expSumLocalAverageBound η' hη'0 2 (by norm_num)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_l2_bound_of_one_separated h82 hη'0 (c := 4) (by norm_num)
  obtain ⟨C₄, hC₄⟩ := h83 η' hη'0 4 (by norm_num)
  set c₇ : ℝ := max C₇ 0 with hc₇
  set c₄ : ℝ := max C₄ 1 with hc₄
  have hc₇0 : 0 ≤ c₇ := le_max_right _ _
  have hc₄0 : 0 < c₄ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Cf : ℝ := 256 * c₇ ^ 3 * Real.sqrt (C₂ * c₄) + 32 * c₇ ^ 3 + 2312 with hCf
  refine ⟨Cf, fun N T T₀ D W hN hNT hD hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have hA0 : 0 ≤ 256 * c₇ ^ 3 * Real.sqrt (C₂ * c₄) + 32 * c₇ ^ 3 := by positivity
  have hDT : 0 ≤ D * T + (N : ℝ) ^ 2 := by positivity
  have hX : (W.card : ℝ) ^ ((1 : ℝ) / 2) * (energy W : ℝ) ^ ((1 : ℝ) / 2) =
      Real.sqrt W.card * Real.sqrt (energy W) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [mul_assoc (Cf * T ^ η * (D * T + (N : ℝ) ^ 2)), hX, ← Finset.sum_product'
    (f := fun n₁ n₂ => if (Nat.gcd n₁ n₂ : ℝ) ≤ D then ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 else 0)]
  set X : ℝ := Real.sqrt W.card * Real.sqrt (energy W) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hQN : (N : ℝ) ^ 2 * X ≤ T ^ η * (D * T + (N : ℝ) ^ 2) * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    calc (N : ℝ) ^ 2 ≤ 1 * (D * T + (N : ℝ) ^ 2) := by nlinarith
      _ ≤ T ^ η * (D * T + (N : ℝ) ^ 2) := by gcongr
  rcases W.eq_empty_or_nonempty with hW0 | hWne
  · have : ∀ p : ℕ × ℕ, (if (Nat.gcd p.1 p.2 : ℝ) ≤ D then
        ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3 else 0) = 0 := fun p => by
      simp only [hW0, expSum, Finset.sum_empty, norm_zero]
      norm_num
    simp only [this, Finset.sum_const_zero]
    positivity
  rcases lt_or_ge T 16 with hT16 | hT16
  · refine (sum_cube_le_of_small hN hT hT16 hW hsep).trans ?_
    have h1 : (2312 : ℝ) ≤ Cf := by rw [hCf]; linarith
    calc 2312 * (N : ℝ) ^ 2 * X = 2312 * ((N : ℝ) ^ 2 * X) := by ring
      _ ≤ Cf * (T ^ η * (D * T + (N : ℝ) ^ 2) * X) :=
          mul_le_mul h1 hQN (by positivity) (by positivity)
      _ = Cf * T ^ η * (D * T + (N : ℝ) ^ 2) * X := by ring
  · have hloc : ∀ v ∈ Set.Icc (2⁻¹ : ℝ) 2, ‖expSum W v‖ ≤
        c₇ * T * (∫ v' in (v - T ^ η' / T)..(v + T ^ η' / T), ‖expSum W v'‖) +
          c₇ * T ^ (-100 : ℝ) := by
      intro v hv
      refine (hC₇ T T₀ v W hT hW hsep hv).trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          hT0.le) ?_
        exact intervalIntegral.integral_nonneg (by
          have : 0 ≤ T ^ η' / T := by positivity
          linarith) fun v _ => norm_nonneg _
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hL4 : ∫ v in (4⁻¹ : ℝ)..4, ‖expSum W v‖ ^ 4 ≤ c₄ * T ^ η' * energy W :=
      ((hC₄ T 1 T₀ W hT le_rfl hW hsep).1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Nat.cast_nonneg _))
    refine (sum_cube_le_of_large hN hT16 hD hη'0 hη'1 hη'η hc₇0 hC₂0 hc₄0 hWne hloc
      (hC₂ T T₀ W hT hW hsep) hL4).trans ?_
    have h1 : 256 * c₇ ^ 3 * Real.sqrt (C₂ * c₄) + 32 * c₇ ^ 3 ≤ Cf := by rw [hCf]; linarith
    calc (256 * c₇ ^ 3 * Real.sqrt (C₂ * c₄) + 32 * c₇ ^ 3) * T ^ η * (D * T + (N : ℝ) ^ 2) * X
        = (256 * c₇ ^ 3 * Real.sqrt (C₂ * c₄) + 32 * c₇ ^ 3) *
            (T ^ η * (D * T + (N : ℝ) ^ 2) * X) := by
          ring
      _ ≤ Cf * (T ^ η * (D * T + (N : ℝ) ^ 2) * X) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Cf * T ^ η * (D * T + (N : ℝ) ^ 2) * X := by ring

/-- **Small gcd terms.** For every $\eta > 0$ there is $C$ such that
for natural $N \ge 1$, reals $T \ge N$ and $D \ge 1$, and every $1$-separated finite set $W$
contained in an interval of length $T$,
$$\sum_{N \le n_1, n_2 \le 2N,\ \gcd(n_1, n_2) \le D} |R_W(n_1/n_2)|^3
\le C T^{\eta} (DT + N^2) |W|^{1/2} E(W)^{1/2}.$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.8)][guth2024largevalues]. -/
public theorem smallGcdBound : SmallGcdBound :=
  smallGcdBound_of_expSumMomentBounds expSumL2Bound expSumL4Bound

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
