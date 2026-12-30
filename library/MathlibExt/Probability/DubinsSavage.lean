/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Martingale.Basic
import MathlibExt.Probability.Statistics.Sequential.Ville

/-!
# The Dubins–Savage inequality

Let `S` be a square-integrable supermartingale with `S 0 ≤ 0` almost surely, for instance a
martingale from `0`, and let `V n = ∑ k < n, E[(S (k+1) - S k)² | ℱ k]` be the sum of the
conditional second moments of its increments; for a martingale these are conditional variances.
For `a ≥ 0` and `b ≥ 0`, the probability that `S n ≥ a V n + b` for some `n` is at most
`1 / (1 + a b)` (`Supermartingale.dubins_savage_ineq`). When the conditional second moments are
almost surely a constant `σ²`, the line is `a σ² n + b`.

## Proof

With `X n = 1 + a b + a² V n - a S n`, the process `M n = 1 / max 1 (X n)` is a nonnegative
supermartingale with `M 0 ≤ 1 / (1 + a b)` almost surely, and it equals `1` when `S n ≥ a V n + b`;
Ville's inequality `MeasureTheory.Supermartingale.ville_maximal_ineq` concludes. For the
supermartingale step, let `v = a² E[(S (n+1) - S n)² | ℱ n]` and `m = X n + v`, both known at time
`n`, with `v ≥ 0` almost surely. On `X n ≥ 1`, apply `1 / max 1 x ≤ 1 / m + (m - x) / m² + (m - x)²
/ m²`, valid for every real `x` and every `m ≥ 1`, to `x = X (n+1)`. After taking conditional
expectations, use `1 / m + v / m² ≤ 1 / (m - v)` for `v ≥ 0` and `m - v = X n ≥ 1`. On `X n < 1`,
use `M (n+1) ≤ 1 = M n`.

The potential `1 / max 1 x` is that of Dubins and Savage, p. 274, Lemma 2 (not read; unverified),
with `x = 1 - a f` in their notation. Their proof concludes by optional stopping; here Ville's
inequality takes its place. For `a > 0` and `b > 0`, the bound here follows from their Theorem, p.
274, stated with conditional means and conditional variances (not read; unverified); for `a = 0` or
`b = 0`, the bound here is `1`.

## References

* L. E. Dubins and L. J. Savage, *A Tchebycheff-like Inequality for Stochastic Processes*,
  Proceedings of the National Academy of Sciences 53(2), 274–275, 1965, p. 274, Theorem and Lemma 2
  (not read; unverified)
-/

@[expose] public section

open MeasureTheory Finset Filter

namespace MeasureTheory

/- The potential `1 / max 1 x` lies below the parabola centred at any `m ≥ 1`. -/
private lemma one_div_max_le (x m : ℝ) (hm : 1 ≤ m) :
    1 / max 1 x ≤ 1 / m + (m - x) / m ^ 2 + (m - x) ^ 2 / m ^ 2 := by
  have hm0 : 0 < m := by linarith
  rcases le_total x 1 with hx | hx
  · rw [max_eq_left hx, ← sub_nonneg]
    have e : 1 / m + (m - x) / m ^ 2 + (m - x) ^ 2 / m ^ 2 - 1 / 1 =
        (1 - x) * (2 * m - x) / m ^ 2 := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · have hx0 : 0 < x := by linarith
    rw [max_eq_right hx, ← sub_nonneg]
    have e : 1 / m + (m - x) / m ^ 2 + (m - x) ^ 2 / m ^ 2 - 1 / x =
        (m - x) ^ 2 * (x - 1) / (m ^ 2 * x) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)

/- The expected value of the parabola is at most `1 / c`. -/
private lemma one_div_add_le {c v : ℝ} (hc : 1 ≤ c) (hv : 0 ≤ v) :
    1 / (c + v) + v / (c + v) ^ 2 ≤ 1 / c := by
  have hc0 : 0 < c := by linarith
  have hcv : 0 < c + v := by linarith
  rw [div_add_div _ _ hcv.ne' (by positivity), div_le_div_iff₀ (by positivity) hc0]
  nlinarith [sq_nonneg v]

/-- **The Dubins–Savage inequality.** Let $(\Omega, \mathbb{P})$ be a probability space with a
filtration $(\mathcal{F}_n)_{n \ge 0}$, and let $(S_n)_{n \ge 0}$ be a real supermartingale with
respect to it, for instance a martingale, with $\mathbb{E}[S_n^2] < \infty$ for every $n$ and
$S_0 \le 0$ almost surely. Let $V_0 = 0$ and
$V_n = \sum_{k < n} \mathbb{E}[(S_{k+1} - S_k)^2 \mid \mathcal{F}_k]$ be the sum of the
conditional second moments of the increments, which for a martingale are their conditional
variances. Let $a \ge 0$ and $b \ge 0$. Then:

1. the probability that $S_n \ge a V_n + b$ for some $n$ is at most $1 / (1 + a b)$;
2. if, for some real $\sigma^2$, every $\mathbb{E}[(S_{k+1} - S_k)^2 \mid \mathcal{F}_k]$ equals
   $\sigma^2$ almost surely, then the probability that $S_n \ge a \sigma^2 n + b$ for some $n$ is
   at most $1 / (1 + a b)$.

Source: L. E. Dubins and L. J. Savage, *A Tchebycheff-like Inequality for Stochastic Processes*,
Proceedings of the National Academy of Sciences 53(2), 274–275, 1965, p. 274, Theorem (not read;
unverified). For $a > 0$ and $b > 0$, their theorem, stated with the conditional means $\mu_k$ and
the conditional variances $v_k$ of the increments, gives probability less than $1 / (1 + a b)$ that
$S_n - S_0 \ge b + \sum_{k < n} \mu_k + a \sum_{k < n} v_k$ for some $n$. Item 1 follows since $S_0
\le 0$, $\mu_k \le 0$ and the conditional second moment is $v_k + \mu_k^2 \ge v_k$ almost surely.
For $a = 0$ or $b = 0$ the non-strict bound in item 1 is simply $1$. Item 2 follows from item 1. The
proof uses the potential of Dubins and Savage, p. 274, Lemma 2 (not read; unverified), with Ville's
inequality in place of optional stopping. -/
theorem Supermartingale.dubins_savage_ineq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ)
    (hL2 : ∀ n, MemLp (S n) 2 μ) (hS0 : S 0 ≤ᵐ[μ] 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let V : ℕ → Ω → ℝ := fun n ω ↦
      ∑ k ∈ range n, (μ[fun ω' ↦ (S (k + 1) ω' - S k ω') ^ 2 | ℱ k]) ω
    μ.real {ω | ∃ n, a * V n ω + b ≤ S n ω} ≤ 1 / (1 + a * b) ∧
    ∀ σ2 : ℝ, (∀ k, μ[fun ω' ↦ (S (k + 1) ω' - S k ω') ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ σ2) →
      μ.real {ω | ∃ n : ℕ, a * σ2 * n + b ≤ S n ω} ≤ 1 / (1 + a * b) := by
  intro V
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Ω → ℝ,
      w = fun k ↦ μ[fun ω' ↦ (S (k + 1) ω' - S k ω') ^ 2 | ℱ k] := ⟨_, rfl⟩
  have hV : ∀ n ω, V n ω = ∑ k ∈ range n, w k ω := fun n ω ↦ by simp [V, hw]
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Ω → ℝ,
      X = fun n ω ↦ 1 + a * b + a ^ 2 * V n ω - a * S n ω := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Ω → ℝ, M = fun n ω ↦ 1 / max 1 (X n ω) := ⟨_, rfl⟩
  have hXsucc : ∀ n ω, X (n + 1) ω = X n ω + a ^ 2 * w n ω - a * (S (n + 1) ω - S n ω) := by
    intro n ω
    simp only [hX, hV, sum_range_succ]
    ring
  -- Measurability.
  have hw_meas : ∀ k, Measurable[ℱ k] (w k) := fun k ↦ by
    rw [hw]
    exact stronglyMeasurable_condExp.measurable
  have hS_meas : ∀ n, Measurable[ℱ n] (S n) := fun n ↦ (hS.stronglyAdapted n).measurable
  have hX_meas : ∀ n, Measurable[ℱ n] (X n) := by
    intro n
    have hVn : Measurable[ℱ n] (fun ω ↦ ∑ k ∈ range n, w k ω) :=
      Finset.measurable_fun_sum _ fun k hk ↦
        (hw_meas k).mono (ℱ.mono (mem_range.1 hk).le) le_rfl
    have e : X n = fun ω ↦ 1 + a * b + a ^ 2 * (∑ k ∈ range n, w k ω) - a * S n ω := by
      funext ω
      simp only [hX, hV]
    rw [e]
    exact ((measurable_const.add (hVn.const_mul _)).sub ((hS_meas n).const_mul _))
  have hpot_meas : Measurable fun x : ℝ ↦ 1 / max 1 x :=
    measurable_const.div (measurable_const.max measurable_id)
  have hM_meas : ∀ n, Measurable[ℱ n] (M n) := fun n ↦ by
    rw [hM]
    exact hpot_meas.comp (hX_meas n)
  have hM_bound : ∀ n ω, 0 ≤ M n ω ∧ M n ω ≤ 1 := by
    intro n ω
    have h1 : (1 : ℝ) ≤ max 1 (X n ω) := le_max_left _ _
    simp only [hM]
    exact ⟨by positivity, (div_le_one (by linarith)).2 h1⟩
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦
    Integrable.of_bound ((hM_meas n).mono (ℱ.le n) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hM_bound n ω).1]
        exact (hM_bound n ω).2)
  -- The supermartingale step.
  have hstep : ∀ n, μ[M (n + 1) | ℱ n] ≤ᵐ[μ] M n := by
    intro n
    set D : Ω → ℝ := fun ω ↦ S (n + 1) ω - S n ω with hD
    set v : Ω → ℝ := fun ω ↦ a ^ 2 * w n ω with hv
    set A : Set Ω := {ω | 1 ≤ X n ω ∧ 0 ≤ v ω} with hA
    have hv_meas : Measurable[ℱ n] v := (hw_meas n).const_mul _
    have hA_meas : MeasurableSet[ℱ n] A :=
      (measurableSet_le measurable_const (hX_meas n)).inter
        (measurableSet_le measurable_const hv_meas)
    set h : Ω → ℝ := fun ω ↦ if ω ∈ A then 1 / (X n ω + v ω) else 1 with hh
    set g : Ω → ℝ := fun ω ↦ if ω ∈ A then 1 / (X n ω + v ω) ^ 2 else 0 with hg
    have hh_meas : Measurable[ℱ n] h :=
      Measurable.ite hA_meas (measurable_const.div ((hX_meas n).add hv_meas)) measurable_const
    have hg_meas : Measurable[ℱ n] g :=
      Measurable.ite hA_meas (measurable_const.div (((hX_meas n).add hv_meas).pow_const 2))
        measurable_const
    have hh_bound : ∀ ω, |h ω| ≤ 1 := by
      intro ω
      simp only [hh]
      split_ifs with hω
      · have : 1 ≤ X n ω + v ω := by linarith [hω.1, hω.2]
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_one (by linarith)).2 this
      · simp
    have hg_nonneg : ∀ ω, 0 ≤ g ω := by
      intro ω
      simp only [hg]
      split_ifs <;> positivity
    have hg_bound : ∀ ω, |g ω| ≤ 1 := by
      intro ω
      simp only [hg]
      split_ifs with hω
      · have : 1 ≤ X n ω + v ω := by linarith [hω.1, hω.2]
        rw [abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).2 (one_le_pow₀ this)
      · simp
    -- The increments and their squares are integrable.
    have hD_int : Integrable D μ := (hS.integrable (n + 1)).sub (hS.integrable n)
    have hD2_int : Integrable (fun ω ↦ D ω ^ 2) μ := ((hL2 (n + 1)).sub (hL2 n)).integrable_sq
    have hZ_int : Integrable (fun ω ↦ a * D ω) μ := hD_int.const_mul a
    have hZ2_int : Integrable (fun ω ↦ (a * D ω) ^ 2) μ := by
      simpa [mul_pow] using hD2_int.const_mul (a ^ 2)
    have hg_ae : AEStronglyMeasurable g μ := (hg_meas.mono (ℱ.le n) le_rfl).aestronglyMeasurable
    have hgZ_int : Integrable (fun ω ↦ g ω * (a * D ω)) μ :=
      hZ_int.bdd_mul hg_ae (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound ω)
    have hgZ2_int : Integrable (fun ω ↦ g ω * (a * D ω) ^ 2) μ :=
      hZ2_int.bdd_mul hg_ae (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound ω)
    have hh_int : Integrable h μ :=
      Integrable.of_bound (hh_meas.mono (ℱ.le n) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh_bound ω)
    -- The pointwise bound by the parabola.
    have hpt : ∀ ω, M (n + 1) ω ≤ h ω + g ω * (a * D ω) + g ω * (a * D ω) ^ 2 := by
      intro ω
      by_cases hω : ω ∈ A
      · have hm : 1 ≤ X n ω + v ω := by linarith [hω.1, hω.2]
        have hx : X (n + 1) ω = (X n ω + v ω) - a * D ω := by
          rw [hXsucc]
        have := one_div_max_le (X (n + 1) ω) (X n ω + v ω) hm
        simp only [hM, hh, hg, hω, ↓reduceIte]
        rw [hx] at this ⊢
        convert this using 2
        · ring
        · ring
      · simp only [hh, hg, hω, ↓reduceIte, zero_mul, add_zero]
        exact (hM_bound (n + 1) ω).2
    have hR_int : Integrable (fun ω ↦ h ω + g ω * (a * D ω) + g ω * (a * D ω) ^ 2) μ :=
      (hh_int.add hgZ_int).add hgZ2_int
    have hmono := condExp_mono (m := ℱ n) (hM_int (n + 1)) hR_int (ae_of_all _ hpt)
    -- The conditional expectation of the parabola.
    have hadd : μ[fun ω ↦ h ω + g ω * (a * D ω) + g ω * (a * D ω) ^ 2 | ℱ n] =ᵐ[μ]
        μ[h | ℱ n] + μ[fun ω ↦ g ω * (a * D ω) | ℱ n] +
          μ[fun ω ↦ g ω * (a * D ω) ^ 2 | ℱ n] := by
      have e1 := condExp_add (hh_int.add hgZ_int) hgZ2_int (ℱ n)
      have e2 := condExp_add hh_int hgZ_int (ℱ n)
      filter_upwards [e1, e2] with ω h1 h2
      simp only [Pi.add_apply] at h1 h2 ⊢
      rw [← h2]
      exact h1
    have hcond_h : μ[h | ℱ n] = h :=
      condExp_of_stronglyMeasurable (ℱ.le n) hh_meas.stronglyMeasurable hh_int
    have hcond_gZ : μ[fun ω ↦ g ω * (a * D ω) | ℱ n] =ᵐ[μ]
        g * μ[fun ω ↦ a * D ω | ℱ n] :=
      condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgZ_int hZ_int
    have hcond_gZ2 : μ[fun ω ↦ g ω * (a * D ω) ^ 2 | ℱ n] =ᵐ[μ]
        g * μ[fun ω ↦ (a * D ω) ^ 2 | ℱ n] :=
      condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgZ2_int hZ2_int
    have hcond_Z : μ[fun ω ↦ a * D ω | ℱ n] ≤ᵐ[μ] 0 := by
      have e1 : (fun ω ↦ a * D ω) = a • D := rfl
      have e2 := condExp_smul (m := ℱ n) (μ := μ) a D
      have e3 : μ[D | ℱ n] =ᵐ[μ] μ[S (n + 1) | ℱ n] - μ[S n | ℱ n] :=
        condExp_sub (hS.integrable (n + 1)) (hS.integrable n) (ℱ n)
      have e4 := hS.condExp_ae_le (Nat.le_succ n)
      have e5 : μ[S n | ℱ n] = S n :=
        condExp_of_stronglyMeasurable (ℱ.le n) (hS.stronglyAdapted n) (hS.integrable n)
      rw [e1]
      filter_upwards [e2, e3, e4] with ω h2 h3 h4
      rw [h2, Pi.smul_apply, h3, Pi.sub_apply, e5, Pi.zero_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.2 h4)
    have hcond_Z2 : μ[fun ω ↦ (a * D ω) ^ 2 | ℱ n] =ᵐ[μ] v := by
      have e1 : (fun ω ↦ (a * D ω) ^ 2) = (a ^ 2) • fun ω ↦ D ω ^ 2 := by
        funext ω
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have e2 := condExp_smul (m := ℱ n) (μ := μ) (a ^ 2) fun ω ↦ D ω ^ 2
      rw [e1]
      filter_upwards [e2] with ω h2
      rw [h2, Pi.smul_apply, smul_eq_mul, hv, hw]
    have hw_nonneg : 0 ≤ᵐ[μ] w n := by
      rw [hw]
      exact condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    filter_upwards [hmono, hadd, hcond_gZ, hcond_gZ2, hcond_Z, hcond_Z2, hw_nonneg] with
      ω h1 h2 h3 h4 h5 h6 h7
    rw [h2, Pi.add_apply, Pi.add_apply, hcond_h, h3, h4, Pi.mul_apply, Pi.mul_apply, h6] at h1
    have h8 := mul_nonpos_of_nonneg_of_nonpos (hg_nonneg ω) h5
    refine (h1.trans (by linarith : _ ≤ h ω + g ω * v ω)).trans ?_
    have hv0 : 0 ≤ v ω := mul_nonneg (sq_nonneg a) h7
    by_cases hω : ω ∈ A
    · simp only [hh, hg, hω, ↓reduceIte, hM]
      rw [max_eq_right hω.1]
      have := one_div_add_le hω.1 hv0
      calc 1 / (X n ω + v ω) + 1 / (X n ω + v ω) ^ 2 * v ω
          = 1 / (X n ω + v ω) + v ω / (X n ω + v ω) ^ 2 := by ring
        _ ≤ 1 / X n ω := this
    · have hlt : X n ω < 1 := by
        by_contra hc
        exact hω ⟨not_lt.1 hc, hv0⟩
      simp only [hh, hg, hω, ↓reduceIte, hM, zero_mul, add_zero]
      rw [max_eq_left hlt.le, div_one]
  have hsup : Supermartingale M ℱ μ :=
    supermartingale_nat (fun n ↦ (hM_meas n).stronglyMeasurable) hM_int hstep
  have hnonneg : 0 ≤ M := fun n ω ↦ (hM_bound n ω).1
  have hville := Supermartingale.ville_maximal_ineq hsup hnonneg one_pos
  -- The starting value.
  have hab : 1 ≤ 1 + a * b := by nlinarith
  have hM0 : ∫ ω, M 0 ω ∂μ ≤ 1 / (1 + a * b) := by
    have e : ∀ᵐ ω ∂μ, M 0 ω ≤ 1 / (1 + a * b) := by
      filter_upwards [hS0] with ω hω
      have hX0 : X 0 ω = 1 + a * b - a * S 0 ω := by simp [hX, hV]
      have h0 : a * S 0 ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hω
      simp only [hM, hX0]
      exact one_div_le_one_div_of_le (by linarith) ((by linarith : _ ≤ _).trans (le_max_right _ _))
    calc ∫ ω, M 0 ω ∂μ ≤ ∫ _, 1 / (1 + a * b) ∂μ :=
          integral_mono_ae (hM_int 0) (integrable_const _) e
      _ = 1 / (1 + a * b) := by rw [integral_const, probReal_univ, one_smul]
  rw [one_mul] at hville
  -- The crossing event lies in the event where the supermartingale reaches `1`.
  have hsub : {ω | ∃ n, a * V n ω + b ≤ S n ω} ⊆ {ω | ∃ n, 1 ≤ M n ω} := by
    rintro ω ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hXle : X n ω ≤ 1 := by
      simp only [hX]
      nlinarith [mul_le_mul_of_nonneg_left hn ha]
    simp only [hM]
    rw [max_eq_left hXle, div_one]
  have item1 : μ.real {ω | ∃ n, a * V n ω + b ≤ S n ω} ≤ 1 / (1 + a * b) :=
    (measureReal_mono hsub).trans (hville.trans hM0)
  refine ⟨item1, fun σ2 hσ ↦ ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ n, V n ω = σ2 * n := by
    have h := ae_all_iff.2 hσ
    filter_upwards [h] with ω hω n
    rw [hV]
    have e : ∀ k ∈ range n, w k ω = σ2 := fun k _ ↦ by rw [hw]; exact hω k
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hle : {ω | ∃ n : ℕ, a * σ2 * n + b ≤ S n ω} ≤ᵐ[μ]
      {ω | ∃ n, a * V n ω + b ≤ S n ω} := by
    filter_upwards [hall] with ω hω
    rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hω n, ← mul_assoc]
    exact hn
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hle)).trans item1

end MeasureTheory
