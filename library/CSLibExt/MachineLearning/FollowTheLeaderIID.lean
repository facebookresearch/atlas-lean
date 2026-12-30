/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Follow the leader on stochastic losses has horizon-free pseudo-regret

Finitely many experts `ι` receive loss vectors `ℓ t : Ω → ι → ℝ` in rounds `t = 0, 1, …`. The
loss vectors are independent across rounds, take values in `[0, 1]`, and have the same means
`m i` in every round; independent and identically distributed losses are a special case. A play
`I t : Ω → ι` follows the leader when it minimizes the cumulative past loss
`∑ s < t, ℓ s ω j` over `j`, with ties broken in any way. If `i⋆` is an expert of smallest mean,
with gaps `Δ i = m i - m i⋆ ≥ 0`, then for every horizon `T` the expected pseudo-regret
`∑ t < T, E[m (I t) - m i⋆]` is at most the sum of `Δ i + 2 / Δ i` over the experts with
`Δ i > 0` (`integral_pseudoRegret_le`). Experts tied with `i⋆` cost nothing.

## Implementation notes

* Following the leader plays `i` in round `t` only if `∑ s < t, (ℓ s i⋆ - ℓ s i) ≥ 0`. The
  summands are independent, lie in `[-1, 1]` and have mean `-Δ i`, so Hoeffding's inequality
  (`ProbabilityTheory.measure_sum_range_ge_le_of_iIndepFun` with
  `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) bounds the probability by
  `exp (-t Δ i ^ 2 / 2)`.
* Summing the geometric series, `∑ t < T, exp (-t x) ≤ 1 / (1 - exp (-x)) ≤ 1 + 1 / x` for
  `x = Δ i ^ 2 / 2 > 0`, because `1 + x ≤ exp x`.
* The leader condition is the condition `Cslib.MachineLearning.FollowTheLeader.IsFTL` (a
  minimizer of the cumulative past loss, ties free) applied at each `ω`. It is stated directly
  because that definition is for the actions `Fin n` and one deterministic loss sequence, while
  here the experts form any finite type and the losses are random.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace CSLibExt.MachineLearning.FollowTheLeaderIID

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]

-- The geometric sum of `exp (-t x)` is at most `1 + 1 / x`, for every number of terms.
private theorem sum_range_exp_neg_mul_le {x : ℝ} (hx : 0 < x) (T : ℕ) :
    ∑ t ∈ range T, exp (-(t * x)) ≤ 1 + 1 / x := by
  set q := exp (-x) with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have hpow : ∀ t : ℕ, exp (-(t * x)) = q ^ t := fun t => by
    rw [hq, ← exp_nat_mul]
    ring_nf
  simp_rw [hpow]
  have hgeom : ∑ t ∈ range T, q ^ t ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ q ^ T := pow_nonneg hq0 T
    rw [div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
    nlinarith
  refine hgeom.trans ?_
  have hex : x + 1 ≤ exp x := add_one_le_exp x
  have hmul : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [div_le_iff₀ (by linarith)]
  have hx' : 1 / x * x = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hex hq0]

omit [Fintype ι] in
-- Hoeffding's bound on the probability that the leader is a given suboptimal expert.
theorem measureReal_leader_eq_le (ℓ : ℕ → Ω → ι → ℝ) (hℓ : ∀ t, Measurable (ℓ t))
    (hind : iIndepFun ℓ P) (h01 : ∀ t ω i, ℓ t ω i ∈ Set.Icc (0 : ℝ) 1) (m : ι → ℝ)
    (hm : ∀ t i, ∫ ω, ℓ t ω i ∂P = m i) (istar : ι) (I : ℕ → Ω → ι)
    (hlead : ∀ t ω j, ∑ s ∈ range t, ℓ s ω (I t ω) ≤ ∑ s ∈ range t, ℓ s ω j) (i : ι)
    (hΔ : m istar ≤ m i) (t : ℕ) :
    P.real {ω | I t ω = i} ≤ exp (-(t * ((m i - m istar) ^ 2 / 2))) := by
  set Δ := m i - m istar with hΔ_def
  set Y : ℕ → Ω → ℝ := fun s ω => ℓ s ω istar - ℓ s ω i + Δ with hY
  have hYind : iIndepFun Y P :=
    hind.comp (fun _ v => v istar - v i + Δ) fun _ =>
      ((measurable_pi_apply istar).sub (measurable_pi_apply i)).add_const _
  have hsub : ∀ s, HasSubgaussianMGF (Y s) 1 P := fun s => by
    have hX : AEMeasurable (fun ω => ℓ s ω istar - ℓ s ω i) P :=
      (((measurable_pi_apply istar).comp (hℓ s)).sub
        ((measurable_pi_apply i).comp (hℓ s))).aemeasurable
    have h := hasSubgaussianMGF_of_mem_Icc (a := -1) (b := 1) hX
      (ae_of_all _ fun ω => by
        have h1 := h01 s ω istar
        have h2 := h01 s ω i
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    have hint : ∀ j, Integrable (fun ω => ℓ s ω j) P := fun j =>
      Integrable.of_mem_Icc 0 1 ((measurable_pi_apply j).comp (hℓ s)).aemeasurable
        (ae_of_all _ fun ω => h01 s ω j)
    have hmean : ∫ ω, (ℓ s ω istar - ℓ s ω i) ∂P = -Δ := by
      rw [integral_sub (hint istar) (hint i), hm, hm, hΔ_def]
      ring
    have hc : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, NNReal.coe_one]
      norm_num
    rw [hc, hmean] at h
    convert h using 2 with ω
    simp only [hY, sub_neg_eq_add]
  have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hYind (n := t)
    (fun s _ => hsub s)
    (ε := t * Δ) (mul_nonneg (Nat.cast_nonneg t) (by linarith))
  have hsubset : {ω | I t ω = i} ⊆ {ω | (t : ℝ) * Δ ≤ ∑ s ∈ range t, Y s ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h := hlead t ω istar
    rw [hω] at h
    simp only [hY, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith
  refine (measureReal_mono hsubset).trans (hhoeff.trans_eq ?_)
  congr 1
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · simp [h0]
  · have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    push_cast
    field_simp

/-- **Follow the leader on stochastic losses has horizon-free pseudo-regret.** Let $\iota$ be a
finite set of experts and $(\Omega, P)$ a probability space. In rounds $t = 0, 1, \dots$ the
experts receive measurable losses $\ell_t(\omega, i) \in [0, 1]$; the loss vectors
$\ell_0, \ell_1, \dots$ are independent, and $\mathbb{E}[\ell_t(\cdot, i)] = m_i$ for every round
$t$ and expert $i$. Let $i^\star$ be an expert with $m_{i^\star} \le m_i$ for every $i$, and write
$\Delta_i = m_i - m_{i^\star} \ge 0$. Let $I_t : \Omega \to \iota$ follow the leader: each event
$\{I_t = i\}$ is measurable, and
$\sum_{s < t} \ell_s(\omega, I_t(\omega)) \le \sum_{s < t} \ell_s(\omega, j)$ for all $\omega$ and
$j$, with ties broken in any way. Then for every horizon $T$,
$$\sum_{t < T} \mathbb{E}\bigl[m_{I_t} - m_{i^\star}\bigr] \le
  \sum_{i \,:\, \Delta_i > 0} \Bigl(\Delta_i + \frac{2}{\Delta_i}\Bigr).$$
When $i^\star$ is the only expert of smallest mean, the sum runs over all $i \ne i^\star$.

Source: derived here. -/
theorem integral_pseudoRegret_le (ℓ : ℕ → Ω → ι → ℝ) (hℓ : ∀ t, Measurable (ℓ t))
    (hind : iIndepFun ℓ P) (h01 : ∀ t ω i, ℓ t ω i ∈ Set.Icc (0 : ℝ) 1) (m : ι → ℝ)
    (hm : ∀ t i, ∫ ω, ℓ t ω i ∂P = m i) (istar : ι) (hbest : ∀ i, m istar ≤ m i)
    (I : ℕ → Ω → ι) (hI : ∀ t i, MeasurableSet {ω | I t ω = i})
    (hlead : ∀ t ω j, ∑ s ∈ range t, ℓ s ω (I t ω) ≤ ∑ s ∈ range t, ℓ s ω j) (T : ℕ) :
    ∑ t ∈ range T, ∫ ω, (m (I t ω) - m istar) ∂P ≤
      ∑ i ∈ univ.filter (fun i => m istar < m i), ((m i - m istar) + 2 / (m i - m istar)) := by
  classical
  -- the expected instantaneous regret as a sum over experts
  have hdecomp : ∀ t, ∫ ω, (m (I t ω) - m istar) ∂P =
      ∑ i ∈ univ.filter (fun i => m istar < m i), (m i - m istar) * P.real {ω | I t ω = i} :=
    fun t => by
    have hfun : (fun ω => m (I t ω) - m istar) =
        fun ω => ∑ i, ({ω | I t ω = i} : Set Ω).indicator (fun _ => m i - m istar) ω := by
      funext ω
      rw [sum_eq_single (I t ω) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    rw [hfun, integral_finsetSum _ fun i _ => (integrable_const _).indicator (hI t i)]
    simp_rw [integral_indicator_const _ (hI t _), smul_eq_mul]
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · ring
    · have : m i = m istar := le_antisymm (not_lt.1 h) (hbest i)
      simp [this]
  simp_rw [hdecomp]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hΔ : 0 < m i - m istar := sub_pos.2 (mem_filter.1 hi).2
  rw [← mul_sum]
  have hsum : ∑ t ∈ range T, P.real {ω | I t ω = i} ≤ 1 + 2 / (m i - m istar) ^ 2 := by
    calc ∑ t ∈ range T, P.real {ω | I t ω = i}
        ≤ ∑ t ∈ range T, exp (-(t * ((m i - m istar) ^ 2 / 2))) :=
          sum_le_sum fun t _ => measureReal_leader_eq_le ℓ hℓ hind h01 m hm istar I hlead i
            (hbest i) t
      _ ≤ 1 + 1 / ((m i - m istar) ^ 2 / 2) := sum_range_exp_neg_mul_le (by positivity) T
      _ = 1 + 2 / (m i - m istar) ^ 2 := by rw [one_div_div]
  calc (m i - m istar) * ∑ t ∈ range T, P.real {ω | I t ω = i}
      ≤ (m i - m istar) * (1 + 2 / (m i - m istar) ^ 2) := mul_le_mul_of_nonneg_left hsum hΔ.le
    _ = (m i - m istar) + 2 / (m i - m istar) := by
        field_simp

end CSLibExt.MachineLearning.FollowTheLeaderIID
