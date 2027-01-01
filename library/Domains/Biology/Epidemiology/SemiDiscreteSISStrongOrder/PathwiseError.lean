/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.CellNoise
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.DriftBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The pathwise error of the semi-discrete scheme

Let `y` be the log-odds of an SIS solution `I` driven by `B` (`BM`, `Params`). The logarithm `Y_n`
of the scheme `X̂_n` is the Euler scheme of the log-odds equation `dy = g(y) dt + σK dB`, with the
same `B`. The difference `e_n = Y_n - y_{t_n}` satisfies `e_{n+1} = A_n e_n - h_n - ρ_n`, where

* `A_n = 1 + Δ m_n` with a difference quotient `m_n` of the drift, so `0 ≤ A_n ≤ 1 + σ²K² Δ` as
  long as `Δ (b + γ) e^U ≤ 1` for the envelope `U`;
* `h_n = σK g'(y_{t_n}) ∫_{t_n}^{t_{n+1}} (B_u - B_{t_n}) du` (`errInc`) has mean zero given the
  past;
* the rest `ρ_n` of the local defect satisfies `|ρ_n| ≤ C Δ e^{3U} (Δ + D_n²)`, where `D_n` bounds
  `|B - B_{t_n}|` on the step (`abs_defect_le`).

If `Δ (b + γ) e^U ≤ 1`, then by `error_recursion` the error `|e_n|` of the logarithm is, up to a
constant factor, at most the maximum absolute value of the partial sums of `h` plus `∑ |ρ_n|`, and
the back-transformed error `|Ŷ_n - I_{t_n}|` is at most `K |e_n|`. If `Δ (b + γ) e^U > 1`, the
back-transformed error, which never exceeds `K`, is at most `K Δ (b + γ) e^U`. Together this gives
the bound `errBound` for the back-transformed error (`pathwise_error`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

/-! ### A scalar recursion -/

/-- For `λ ≥ 0`, the recursion `e_{n+1} = A_n e_n - h_n - ρ_n`, `n < N`, with `e_0 = 0` and
`0 ≤ A_n ≤ 1 + λ` is stable: if the absolute partial sums `|∑_{k < n} h_k|`, `n ≤ N`, are at most
`M`, then `|e_n| ≤ 2 (1 + 2λ)^N (M + ∑_{k < N} |ρ_k|)` for `n ≤ N`. -/
private theorem error_recursion {N : ℕ} {e h ρ A : ℕ → ℝ} {lam M : ℝ} (hlam : 0 ≤ lam)
    (h0 : e 0 = 0) (hstep : ∀ n < N, e (n + 1) = A n * e n - h n - ρ n)
    (hA0 : ∀ n < N, 0 ≤ A n) (hA1 : ∀ n < N, A n ≤ 1 + lam)
    (hM : ∀ n ≤ N, |∑ k ∈ Finset.range n, h k| ≤ M) {n : ℕ} (hn : n ≤ N) :
    |e n| ≤ 2 * (1 + 2 * lam) ^ N * (M + ∑ k ∈ Finset.range N, |ρ k|) := by
  have hM0 : 0 ≤ M := by simpa using hM 0 (Nat.zero_le N)
  have hq : 1 ≤ 1 + 2 * lam := by linarith
  have hρ0 (n : ℕ) : 0 ≤ ∑ k ∈ Finset.range n, |ρ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMW (n : ℕ) : M ≤ (1 + 2 * lam) ^ n * (M + ∑ k ∈ Finset.range n, |ρ k|) :=
    (le_add_of_nonneg_right (hρ0 n)).trans
      (le_mul_of_one_le_left (add_nonneg hM0 (hρ0 n)) (one_le_pow₀ hq))
  have key : ∀ n ≤ N, |e n + ∑ k ∈ Finset.range n, h k| ≤
      (1 + 2 * lam) ^ n * (M + ∑ k ∈ Finset.range n, |ρ k|) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa [h0] using hM0
    | succ n ih =>
      intro hn
      have hnN : n < N := hn
      have ih' := ih hnN.le
      have hMn := (hM n hnN.le).trans (hMW n)
      have hW0 := hM0.trans (hMW n)
      have hA0' := hA0 n hnN
      have hA1' := hA1 n hnN
      have he : e (n + 1) + ∑ k ∈ Finset.range (n + 1), h k =
          A n * (e n + ∑ k ∈ Finset.range n, h k) +
            (1 - A n) * (∑ k ∈ Finset.range n, h k) - ρ n := by
        rw [hstep n hnN, Finset.sum_range_succ]
        ring
      set Z := e n + ∑ k ∈ Finset.range n, h k
      set S := ∑ k ∈ Finset.range n, h k
      set W := (1 + 2 * lam) ^ n * (M + ∑ k ∈ Finset.range n, |ρ k|) with hW
      have hcomb : |A n * Z + (1 - A n) * S| ≤ (1 + 2 * lam) * W := by
        have h1 : |A n * Z| ≤ A n * W := by
          rw [abs_mul, abs_of_nonneg hA0']
          exact mul_le_mul_of_nonneg_left ih' hA0'
        rcases le_total (A n) 1 with h2 | h2
        · have h3 : |(1 - A n) * S| ≤ (1 - A n) * W := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
            exact mul_le_mul_of_nonneg_left hMn (sub_nonneg.2 h2)
          have h4 := mul_nonneg hlam hW0
          linarith [abs_add_le (A n * Z) ((1 - A n) * S)]
        · have h3 : |(1 - A n) * S| ≤ (A n - 1) * W := by
            rw [abs_mul, abs_of_nonpos (sub_nonpos.2 h2), neg_sub]
            exact mul_le_mul_of_nonneg_left hMn (sub_nonneg.2 h2)
          have h4 := mul_le_mul_of_nonneg_right hA1' hW0
          linarith [abs_add_le (A n * Z) ((1 - A n) * S)]
      have hpow : (1 : ℝ) ≤ (1 + 2 * lam) ^ (n + 1) := one_le_pow₀ hq
      have h5 := le_mul_of_one_le_left (abs_nonneg (ρ n)) hpow
      rw [he, Finset.sum_range_succ]
      calc _ ≤ |A n * Z + (1 - A n) * S| + |ρ n| := abs_sub _ _
        _ ≤ (1 + 2 * lam) * W + (1 + 2 * lam) ^ (n + 1) * |ρ n| := add_le_add hcomb h5
        _ = _ := by
            rw [hW]
            ring
  have h1 := key n hn
  have h2 := hM n hn
  have hmono : (1 + 2 * lam) ^ n * (M + ∑ k ∈ Finset.range n, |ρ k|) ≤
      (1 + 2 * lam) ^ N * (M + ∑ k ∈ Finset.range N, |ρ k|) := by
    refine mul_le_mul (pow_le_pow_right₀ hq hn) (add_le_add_right ?_ M)
      (add_nonneg hM0 (hρ0 n)) (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ ↦ abs_nonneg _
  have h3 : |e n| ≤ |e n + ∑ k ∈ Finset.range n, h k| + |∑ k ∈ Finset.range n, h k| := by
    have := abs_sub (e n + ∑ k ∈ Finset.range n, h k) (∑ k ∈ Finset.range n, h k)
    rwa [add_sub_cancel_right] at this
  linarith [hMW N]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {B I : ℝ≥0 → Ω → ℝ} {K β b γ σ I₀ : ℝ}

/-! ### The logarithm of the scheme -/

/-- `t_{n+1} = t_n + Δ` for the grid points `t_n = n Δ`: `add_one_mul` at the cast of `n`. -/
theorem gridPt_succ (Δ : ℝ≥0) (n : ℕ) : gridPt Δ (n + 1) = gridPt Δ n + Δ := by
  rw [gridPt, gridPt, Nat.cast_succ]
  exact add_one_mul (n : ℝ≥0) Δ

private theorem schemeX_pos (hp : Params K β b γ σ I₀) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (n : ℕ) (ω : Ω) :
    0 < schemeX B K β b γ σ I₀ Δ n ω := by
  induction n with
  | zero => exact div_pos hp.I₀_mem.1 (sub_pos.2 hp.I₀_mem.2)
  | succ n ih => exact mul_pos ih (Real.exp_pos _)

/-- The logarithm of the scheme. -/
private noncomputable def logScheme (B : ℝ≥0 → Ω → ℝ) (K β b γ σ I₀ : ℝ) (Δ : ℝ≥0) (n : ℕ)
    (ω : Ω) : ℝ :=
  Real.log (schemeX B K β b γ σ I₀ Δ n ω)

private theorem exp_logScheme (hp : Params K β b γ σ I₀) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (n : ℕ)
    (ω : Ω) :
    Real.exp (logScheme B K β b γ σ I₀ Δ n ω) = schemeX B K β b γ σ I₀ Δ n ω :=
  Real.exp_log (schemeX_pos hp B Δ n ω)

/-- The logarithm of the scheme is the Euler scheme of the log-odds equation. -/
private theorem logScheme_succ (hp : Params K β b γ σ I₀) (B : ℝ≥0 → Ω → ℝ) (Δ : ℝ≥0) (n : ℕ)
    (ω : Ω) :
    logScheme B K β b γ σ I₀ Δ (n + 1) ω = logScheme B K β b γ σ I₀ Δ n ω +
      Δ * logDrift K β b γ σ (logScheme B K β b γ σ I₀ Δ n ω) +
      σ * K * (B (gridPt Δ (n + 1)) ω - B (gridPt Δ n) ω) := by
  have h := schemeX_pos hp B Δ n ω
  rw [logDrift, exp_logScheme hp, logScheme, schemeX, Real.log_mul h.ne' (Real.exp_pos _).ne',
    Real.log_exp, logScheme]
  ring

/-- The logarithm of the scheme is at most the envelope at the grid points `t_n ≤ T`. -/
private theorem logScheme_le (hB : BM P F B) (hp : Params K β b γ σ I₀) {Δ T : ℝ≥0} {n : ℕ}
    (hn : gridPt Δ n ≤ T) (ω : Ω) :
    logScheme B K β b γ σ I₀ Δ n ω ≤ envU K β b γ σ I₀ B T ω := by
  have hc := driftBd_pos hp
  have hσK : 0 ≤ σ * K := (mul_pos hp.σ_pos hp.K_pos).le
  have h1 : logScheme B K β b γ σ I₀ Δ n ω ≤ |logOdds K I₀| +
      driftBd K β b γ σ * (gridPt Δ n : ℝ≥0) + σ * K * (B (gridPt Δ n) ω - B 0 ω) := by
    clear hn
    induction n with
    | zero =>
      have h0 : gridPt Δ 0 = 0 := by simp [gridPt]
      rw [h0, NNReal.coe_zero, mul_zero, sub_self, mul_zero, add_zero, add_zero]
      exact le_abs_self _
    | succ n ih =>
      rw [logScheme_succ hp]
      have h2 := mul_le_mul_of_nonneg_left
        (logDrift_lt hp (logScheme B K β b γ σ I₀ Δ n ω)).le Δ.coe_nonneg
      have h3 : ((gridPt Δ (n + 1) : ℝ≥0) : ℝ) = (gridPt Δ n : ℝ≥0) + Δ := by
        rw [gridPt_succ, NNReal.coe_add]
      rw [h3]
      linarith
  have h2 := abs_le.1 (abs_le_supAbs (hB.cont ω) hn)
  have h3 := abs_le.1 (abs_le_supAbs (s := 0) (hB.cont ω) (bot_le (a := T)))
  have h4 : σ * K * (B (gridPt Δ n) ω - B 0 ω) ≤ σ * K * (2 * supAbs B T ω) :=
    mul_le_mul_of_nonneg_left (by linarith [h2.2, h3.1]) hσK
  have h5 : driftBd K β b γ σ * (gridPt Δ n : ℝ≥0) ≤ driftBd K β b γ σ * T :=
    mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hn) hc.le
  unfold envU
  linarith

/-! ### The local defect -/

/-- The constant of the second-order part of the local defect. -/
noncomputable def defectC (K β b γ σ : ℝ) : ℝ :=
  3 * driftBd K β b γ σ ^ 3 + 2 * driftBd K β b γ σ * (σ * K) ^ 2

theorem defectC_nonneg (hp : Params K β b γ σ I₀) : 0 ≤ defectC K β b γ σ := by
  have h := driftBd_pos hp
  unfold defectC
  positivity

/-- **The local defect** `∫_t^{t+Δ} g(y) - Δ g(y_t)` of the Euler step over `[t, t + Δ]`, `Δ ≤ 1`,
for a path with `y_t = y₀ + ∫_0^t g(y) + σK B_t` that is at most `U`, `U ≥ 0`, up to time `t + Δ`:
it differs from `σK g'(y_t) ∫_t^{t+Δ} (B_u - B_t) du` by at most `Δ C e^{3U} (Δ + D²)`, with
`C = defectC` and `D = cellSup B t Δ`. -/
private theorem abs_defect_le (hB : BM P F B) (hp : Params K β b γ σ I₀) {ω : Ω} {y : ℝ≥0 → ℝ}
    (hy : Continuous y) {y₀ : ℝ}
    (heq : ∀ t, y t = y₀ + (∫ u in (0 : ℝ)..t, logDrift K β b γ σ (y u.toNNReal)) +
      σ * K * B t ω)
    {t Δ : ℝ≥0} (hΔ1 : Δ ≤ 1) {U : ℝ} (hU : 0 ≤ U) (hyU : ∀ s ≤ t + Δ, y s ≤ U) :
    |(∫ u in (t : ℝ)..((t + Δ : ℝ≥0) : ℝ), logDrift K β b γ σ (y u.toNNReal)) -
        Δ * logDrift K β b γ σ (y t) -
        σ * K * logDriftD1 K b γ σ (y t) * cellInt B t Δ ω| ≤
      Δ * (defectC K β b γ σ * Real.exp (3 * U) * (Δ + cellSup B t Δ ω ^ 2)) := by
  set g := logDrift K β b γ σ with hg
  set c := driftBd K β b γ σ with hc
  set E := Real.exp U with hE
  set d := logDriftD1 K b γ σ (y t) with hd
  have hc1 : 1 ≤ c := one_le_driftBd hp
  have hE1 : 1 ≤ E := Real.one_le_exp hU
  have hΔ1' : (Δ : ℝ) ≤ 1 := by exact_mod_cast hΔ1
  have hΔ0 := Δ.coe_nonneg
  have ht : t ≤ t + Δ := le_add_of_nonneg_right bot_le
  have hgc : Continuous fun u : ℝ ↦ g (y u.toNNReal) :=
    (continuous_logDrift K β b γ σ).comp (hy.comp continuous_real_toNNReal)
  have hBc := continuous_path hB ω
  have hdle : |d| ≤ c * E := abs_logDriftD1_le hp (hyU t ht) hU
  have hE3 : Real.exp (3 * U) = E ^ 3 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  -- the defect as one integral
  have hint : (∫ u in (t : ℝ)..((t + Δ : ℝ≥0) : ℝ), g (y u.toNNReal)) - Δ * g (y t) -
      σ * K * d * cellInt B t Δ ω = ∫ u in (t : ℝ)..((t + Δ : ℝ≥0) : ℝ),
        (g (y u.toNNReal) - g (y t) - σ * K * d * (B u.toNNReal ω - B t ω)) := by
    have i1 : IntervalIntegrable (fun u : ℝ ↦ g (y u.toNNReal)) volume t ((t + Δ : ℝ≥0) : ℝ) :=
      hgc.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun _ : ℝ ↦ g (y t)) volume t ((t + Δ : ℝ≥0) : ℝ) :=
      continuous_const.intervalIntegrable _ _
    have i12 : IntervalIntegrable (fun u : ℝ ↦ g (y u.toNNReal) - g (y t)) volume t
        ((t + Δ : ℝ≥0) : ℝ) := i1.sub i2
    have i3 : IntervalIntegrable (fun u : ℝ ↦ σ * K * d * (B u.toNNReal ω - B t ω)) volume t
        ((t + Δ : ℝ≥0) : ℝ) :=
      (continuous_const.mul (hBc.sub continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i12 i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, cell_length, cellInt,
      smul_eq_mul]
  have hbound : ∀ u ∈ Set.uIoc (t : ℝ) ((t + Δ : ℝ≥0) : ℝ),
      ‖g (y u.toNNReal) - g (y t) - σ * K * d * (B u.toNNReal ω - B t ω)‖ ≤
        defectC K β b γ σ * E ^ 3 * (Δ + cellSup B t Δ ω ^ 2) := by
    intro u hu
    rw [Set.uIoc_of_le (cell_le t Δ)] at hu
    obtain ⟨h1, h2⟩ := mem_cell (Set.Ioc_subset_Icc_self hu)
    have hu0 : (0 : ℝ) ≤ u := t.coe_nonneg.trans hu.1.le
    set A := ∫ r in (t : ℝ)..u, g (y r.toNNReal) with hA
    set D := cellSup B t Δ ω with hD
    set v := B u.toNNReal ω - B t ω with hv
    have hvD : |v| ≤ D := abs_increment_le hB h1 h2 ω
    -- the increment of `y`
    have hyinc : y u.toNNReal - y t = A + σ * K * v := by
      have e1 := heq u.toNNReal
      have e2 := heq t
      rw [Real.coe_toNNReal u hu0] at e1
      have e3 := intervalIntegral.integral_interval_sub_left
        (hgc.intervalIntegrable (μ := volume) 0 u) (hgc.intervalIntegrable (μ := volume) 0 t)
      rw [hA, ← e3, hv]
      linarith
    have hAle : |A| ≤ c * E * Δ := by
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t : ℝ)) (b := u)
        (C := c * E) (f := fun r ↦ g (y r.toNNReal)) (fun r hr ↦ by
          rw [Set.uIoc_of_le hu.1.le] at hr
          have h4 := (mem_cell (t := t) (Δ := Δ) ⟨hr.1.le, hr.2.trans hu.2⟩).2
          exact abs_logDrift_le hp (hyU _ h4) hU)
      rw [abs_of_nonneg (sub_nonneg.2 hu.1.le)] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := cell_length t Δ
      linarith [hu.2]
    have htay := drift_taylor hp (hyU t ht) (hyU _ h2) hU
    rw [hyinc] at htay
    have hsplit : g (y u.toNNReal) - g (y t) - σ * K * d * v =
        (g (y u.toNNReal) - g (y t) - d * (A + σ * K * v)) + d * A := by ring
    have hdA : |d * A| ≤ c * E * (c * E * Δ) := by
      rw [abs_mul]
      exact mul_le_mul hdle hAle (abs_nonneg _) (by positivity)
    have hsq : (A + σ * K * v) ^ 2 ≤ 2 * (c * E * Δ) ^ 2 + 2 * ((σ * K) ^ 2 * D ^ 2) := by
      have h3 : A ^ 2 ≤ (c * E * Δ) ^ 2 := by
        rw [← sq_abs A]
        exact pow_le_pow_left₀ (abs_nonneg _) hAle 2
      have h4 : v ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs v]
        exact pow_le_pow_left₀ (abs_nonneg _) hvD 2
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (σ * K))
      have h6 : (A + σ * K * v) ^ 2 ≤ 2 * (A ^ 2 + (σ * K * v) ^ 2) := add_sq_le
      rw [mul_pow (σ * K) v] at h6
      linarith
    have hD0 : 0 ≤ D := cellSup_nonneg B t Δ ω
    rw [Real.norm_eq_abs, hsplit]
    refine (abs_add_le _ _).trans ((add_le_add (htay.trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))) hdA).trans ?_)
    -- collect the powers of `c`, `E` and `Δ`
    have hE2 : E ≤ E ^ 3 := le_self_pow₀ hE1 (by norm_num)
    have hE23 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
    have hc23 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc1 (by norm_num)
    have hΔ2 : (Δ : ℝ) ^ 2 ≤ Δ := pow_le_of_le_one hΔ0 hΔ1' two_ne_zero
    have t1 : c * E * (2 * (c * E * Δ) ^ 2) ≤ 2 * c ^ 3 * E ^ 3 * Δ := by
      calc _ = 2 * c ^ 3 * E ^ 3 * (Δ : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hΔ2 (by positivity)
    have t2 : c * E * (2 * ((σ * K) ^ 2 * D ^ 2)) ≤ 2 * c * (σ * K) ^ 2 * E ^ 3 * D ^ 2 := by
      calc _ = 2 * c * (σ * K) ^ 2 * D ^ 2 * E := by ring
        _ ≤ 2 * c * (σ * K) ^ 2 * D ^ 2 * E ^ 3 :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
        _ = _ := by ring
    have t3 : c * E * (c * E * Δ) ≤ c ^ 3 * E ^ 3 * Δ := by
      calc _ = c ^ 2 * E ^ 2 * Δ := by ring
        _ ≤ c ^ 3 * E ^ 3 * Δ := by
          refine mul_le_mul_of_nonneg_right ?_ hΔ0
          exact mul_le_mul hc23 hE23 (by positivity) (by positivity)
    have t4 : 0 ≤ 3 * c ^ 3 * E ^ 3 * D ^ 2 := by positivity
    have t5 : 0 ≤ 2 * c * (σ * K) ^ 2 * E ^ 3 * Δ := by positivity
    unfold defectC
    rw [← hc]
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [cell_length, abs_of_nonneg hΔ0, Real.norm_eq_abs] at h
  rw [hint, hE3, mul_comm (Δ : ℝ)]
  exact h

/-! ### The error bound -/

/-- The increment `σK g'(y_{t_n}) ∫_{t_n}^{t_{n+1}} (B_u - B_{t_n}) du` of the error martingale,
where `y` are the log-odds of `I`. -/
noncomputable def errInc (B I : ℝ≥0 → Ω → ℝ) (K b γ σ : ℝ) (Δ : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  σ * K * logDriftD1 K b γ σ (logOdds K (I (gridPt Δ n) ω)) * cellInt B (gridPt Δ n) Δ ω

/-- The maximum over `n ≤ N` of the absolute value `|∑_{k < n} errInc k|` of the error
martingale. -/
noncomputable def errMax (B I : ℝ≥0 → Ω → ℝ) (K b γ σ : ℝ) (Δ : ℝ≥0) (N : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun n ↦
    |∑ k ∈ Finset.range n, errInc B I K b γ σ Δ k ω|

/-- The bound of `pathwise_error` for the back-transformed error `|Ŷ_n - I_{t_n}|`, `n ≤ N`:
`2 K e^{2 σ²K² T}` times the sum of `errMax` and of the bound `C e^{3U} (T Δ + Δ ∑_{k < N} D_k²)`
for the defects `ρ_k`, plus the bound `K (b + γ) Δ e^U` for the case `Δ (b + γ) e^U > 1`. Here
`U = envU`, `C = defectC` and `D_k` is `cellSup` on the `k`-th step. -/
noncomputable def errBound (B I : ℝ≥0 → Ω → ℝ) (K β b γ σ I₀ : ℝ) (Δ T : ℝ≥0) (N : ℕ)
    (ω : Ω) : ℝ :=
  K * (2 * Real.exp (2 * (σ ^ 2 * K ^ 2) * T)) * (errMax B I K b γ σ Δ N ω +
    defectC K β b γ σ * (Real.exp (3 * envU K β b γ σ I₀ B T ω) *
      (T * Δ + Δ * ∑ k ∈ Finset.range N, cellSup B (gridPt Δ k) Δ ω ^ 2))) +
    K * (b + γ) * (Δ * Real.exp (1 * envU K β b γ σ I₀ B T ω))

theorem errMax_nonneg (B I : ℝ≥0 → Ω → ℝ) (K b γ σ : ℝ) (Δ : ℝ≥0) (N : ℕ) (ω : Ω) :
    0 ≤ errMax B I K b γ σ Δ N ω :=
  (abs_nonneg _).trans (Finset.le_sup' (fun n ↦ |∑ k ∈ Finset.range n, errInc B I K b γ σ Δ k ω|)
    (Finset.mem_range.2 (Nat.succ_pos N)))

/-- The sigmoid function is `1`-Lipschitz. -/
private theorem abs_sigmoid_sub_le (x y : ℝ) : |Real.sigmoid x - Real.sigmoid y| ≤ |x - y| := by
  have hb : ∀ z ∈ (Set.univ : Set ℝ), ‖Real.sigmoid z * (1 - Real.sigmoid z)‖ ≤ 1 := by
    intro z _
    have h1 := Real.sigmoid_nonneg z
    have h2 := Real.sigmoid_le_one z
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_sigmoid z).hasDerivWithinAt) hb (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

private theorem mul_sigmoid_logOdds {x : ℝ} (hx : x ∈ Set.Ioo 0 K) :
    K * Real.sigmoid (logOdds K x) = x := by
  have h1 : K - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : K ≠ 0 := (hx.1.trans hx.2).ne'
  have h3 : x ≠ 0 := hx.1.ne'
  have h4 : 1 + (x / (K - x))⁻¹ = K / x := by
    field_simp
    ring
  rw [Real.sigmoid_def, Real.exp_neg, exp_logOdds hx, h4]
  field_simp

/-- **The pathwise error of the scheme.** Let `I` solve the SIS equation driven by `B` as in `BM`,
with parameters as in `Params`. For `Δ ≤ 1` and `t_N ≤ T`, almost surely the error `|Ŷ_n - I_{t_n}|`
at each of the grid points `t_0, …, t_N` is at most `errBound`. -/
theorem pathwise_error [IsProbabilityMeasure P] (hB : BM P F B) (hp : Params K β b γ σ I₀)
    (hI : IsSISSolution P F B K β b γ σ I₀ I) {Δ T : ℝ≥0} (hΔ1 : Δ ≤ 1) {N : ℕ}
    (hN : gridPt Δ N ≤ T) :
    ∀ᵐ ω ∂P, ∀ n ≤ N, |schemeY K (schemeX B K β b γ σ I₀ Δ) n ω - I (gridPt Δ n) ω| ≤
      errBound B I K β b γ σ I₀ Δ T N ω := by
  filter_upwards [logOdds_eq hB hp hI, hI.mem_Ioo, abs_logOdds_le hB hp hI T, hI.init]
    with ω heq hmem hle hinit n hn
  have hK := hp.K_pos
  have hbγ : 0 < b + γ := by linarith [hp.γ_pos, hp.b_nonneg]
  have hΔ0 := Δ.coe_nonneg
  set U := envU K β b γ σ I₀ B T ω with hUdef
  have hU0 : 0 ≤ U := envU_nonneg hp B T ω
  have hgrid {n : ℕ} (hn : n ≤ N) : gridPt Δ n ≤ T := by
    refine le_trans ?_ hN
    simp only [gridPt]
    gcongr
  set y : ℝ≥0 → ℝ := fun t ↦ logOdds K (I t ω) with hy
  have hyc : Continuous y := continuous_logOdds_path (hI.continuous ω) hmem
  have hyU : ∀ s ≤ T, y s ≤ U := fun s hs ↦ (le_abs_self _).trans (hle s hs)
  set Y : ℕ → ℝ := fun n ↦ logScheme B K β b γ σ I₀ Δ n ω with hY
  have hYU {n : ℕ} (hn : n ≤ N) : Y n ≤ U := logScheme_le hB hp (hgrid hn) ω
  -- the error in terms of the logarithms
  have hD0 := defectC_nonneg hp
  have hM0 := errMax_nonneg B I K b γ σ Δ N ω
  have hS0 : 0 ≤ ∑ k ∈ Finset.range N, cellSup B (gridPt Δ k) Δ ω ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have herr : schemeY K (schemeX B K β b γ σ I₀ Δ) n ω - I (gridPt Δ n) ω =
      K * (Real.sigmoid (Y n) - Real.sigmoid (y (gridPt Δ n))) := by
    have h : Real.sigmoid (Y n) = Real.exp (Y n) / (1 + Real.exp (Y n)) := by
      rw [Real.sigmoid_def, Real.exp_neg]
      field_simp
      ring
    rw [mul_sub, mul_sigmoid_logOdds (hmem _), h, exp_logScheme hp, schemeY, mul_div_assoc]
  have hT0 := T.coe_nonneg
  have hfirst : 0 ≤ K * (2 * Real.exp (2 * (σ ^ 2 * K ^ 2) * T)) *
      (errMax B I K b γ σ Δ N ω + defectC K β b γ σ * (Real.exp (3 * U) *
        (T * Δ + Δ * ∑ k ∈ Finset.range N, cellSup B (gridPt Δ k) Δ ω ^ 2))) := by positivity
  have hsecond : 0 ≤ K * (b + γ) * (Δ * Real.exp (1 * U)) := by positivity
  rw [herr, abs_mul, abs_of_pos hK]
  unfold errBound
  rw [← hUdef]
  by_cases hgood : Δ * ((b + γ) * Real.exp U) ≤ 1
  · -- the good event: the recursion is stable
    refine le_trans ?_ (le_add_of_nonneg_right hsecond)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sigmoid_sub_le _ _).trans ?_) hK.le
    set h : ℕ → ℝ := fun n ↦ errInc B I K b γ σ Δ n ω with hh
    set ρ : ℕ → ℝ := fun n ↦ (∫ u in ((gridPt Δ n : ℝ≥0) : ℝ)..((gridPt Δ n + Δ : ℝ≥0) : ℝ),
      logDrift K β b γ σ (y u.toNNReal)) - Δ * logDrift K β b γ σ (y (gridPt Δ n)) - h n with hρ
    have hslope (n : ℕ) (hn : n < N) := drift_slope hp (hyU _ (hgrid hn.le)) (hYU hn.le)
    choose! m hm1 hm2 hm3 using hslope
    have hlam : 0 ≤ σ ^ 2 * K ^ 2 * (Δ : ℝ) := by positivity
    have hrec := error_recursion (N := N) (e := fun n ↦ Y n - y (gridPt Δ n)) (h := h) (ρ := ρ)
      (A := fun n ↦ 1 + Δ * m n) (lam := σ ^ 2 * K ^ 2 * Δ) (M := errMax B I K b γ σ Δ N ω) hlam
      (by
        have h0 : gridPt Δ 0 = 0 := by simp [gridPt]
        simp only [hY, hy, h0, hinit]
        rw [logScheme, schemeX, logOdds, sub_self])
      (by
        intro n hn
        have e1 := heq (gridPt Δ (n + 1))
        have e2 := heq (gridPt Δ n)
        have hgc : Continuous fun u : ℝ ↦ logDrift K β b γ σ (y u.toNNReal) :=
          (continuous_logDrift K β b γ σ).comp (hyc.comp continuous_real_toNNReal)
        have e3 := intervalIntegral.integral_interval_sub_left
          (hgc.intervalIntegrable (μ := volume) 0 (gridPt Δ n + Δ : ℝ≥0))
          (hgc.intervalIntegrable (μ := volume) 0 (gridPt Δ n))
        have e4 := hm3 n hn
        have e5 : Y (n + 1) = Y n + Δ * logDrift K β b γ σ (Y n) +
            σ * K * (B (gridPt Δ (n + 1)) ω - B (gridPt Δ n) ω) := logScheme_succ hp B Δ n ω
        have e6 : (1 + Δ * m n) * (Y n - y (gridPt Δ n)) = Y n - y (gridPt Δ n) +
            Δ * (logDrift K β b γ σ (Y n) - logDrift K β b γ σ (y (gridPt Δ n))) := by
          rw [e4]
          ring
        simp only [hρ]
        rw [e6, e5, ← e3]
        rw [gridPt_succ] at e1 ⊢
        simp only [hy] at e1 e2 ⊢
        rw [e1, e2]
        ring)
      (by
        intro n hn
        have h1 := mul_le_mul_of_nonneg_left (hm1 n hn) hΔ0
        rw [mul_neg] at h1
        linarith)
      (by
        intro n hn
        have h1 := mul_le_mul_of_nonneg_left (hm2 n hn) hΔ0
        linarith)
      (fun n hn ↦ Finset.le_sup' (fun n ↦ |∑ k ∈ Finset.range n, errInc B I K b γ σ Δ k ω|)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) hn
    refine hrec.trans ?_
    -- the growth factor
    have hgrow : (1 + 2 * (σ ^ 2 * K ^ 2 * (Δ : ℝ))) ^ N ≤ Real.exp (2 * (σ ^ 2 * K ^ 2) * T) := by
      calc _ ≤ Real.exp (2 * (σ ^ 2 * K ^ 2 * (Δ : ℝ))) ^ N := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            rw [add_comm]
            exact Real.add_one_le_exp _
        _ = Real.exp (2 * (σ ^ 2 * K ^ 2) * (gridPt Δ N : ℝ≥0)) := by
            rw [← Real.exp_nat_mul, gridPt]
            congr 1
            push_cast
            ring
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hN)
            (by positivity))
    -- the sum of the second-order defects
    have hrho : ∑ k ∈ Finset.range N, |ρ k| ≤ defectC K β b γ σ * (Real.exp (3 * U) *
        (T * Δ + Δ * ∑ k ∈ Finset.range N, cellSup B (gridPt Δ k) Δ ω ^ 2)) := by
      have h1 : ∀ k ∈ Finset.range N, |ρ k| ≤ Δ * (defectC K β b γ σ * Real.exp (3 * U) *
          (Δ + cellSup B (gridPt Δ k) Δ ω ^ 2)) := by
        intro k hk
        have hk' := Finset.mem_range.1 hk
        refine abs_defect_le hB hp hyc heq hΔ1 hU0 fun s hs ↦ hyU s (hs.trans ?_)
        rw [← gridPt_succ]
        exact hgrid hk'
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have h2 : (N : ℝ) * Δ ≤ T := by
        have := NNReal.coe_le_coe.2 hN
        rwa [gridPt, NNReal.coe_mul, NNReal.coe_natCast] at this
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity :
        0 ≤ defectC K β b γ σ * Real.exp (3 * U) * (Δ : ℝ))
      linarith
    have hsum0 : 0 ≤ errMax B I K b γ σ Δ N ω + ∑ k ∈ Finset.range N, |ρ k| :=
      add_nonneg hM0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgrow zero_le_two) (add_le_add_right hrho _)
      hsum0 (by positivity)
  · -- the bad event: the error is at most `K`
    refine le_trans ?_ (le_add_of_nonneg_left hfirst)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have h1 := Real.sigmoid_nonneg (Y n)
    have h2 := Real.sigmoid_le_one (Y n)
    have h3 := Real.sigmoid_nonneg (y (gridPt Δ n))
    have h4 := Real.sigmoid_le_one (y (gridPt Δ n))
    have h5 : |Real.sigmoid (Y n) - Real.sigmoid (y (gridPt Δ n))| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [one_mul]
    push Not at hgood
    linarith

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
