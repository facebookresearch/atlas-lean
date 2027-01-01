/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delay before the first resource increase

One iteration is one reproductive pulse. Both densities are dimensionless, with consumers
first. Recovery here means the onset of growth, not passage through a prescribed density.

Page credit: J. Arroyo-Esquivel, A. Hastings and M. L. Baskett, *Characterizing long transients
in consumer-resource systems with group defense and discrete reproductive pulses*, Bulletin of
Mathematical Biology (2022), Model, Eqs. (4)–(5), Theorem 1 and Eq. (7) (not read; unverified).
-/

@[expose] public section

noncomputable section

open Filter Real Set Topology

namespace Domains.Biology.PopulationDynamics.PulsedConsumerResource

/-- Survival fractions `δp, δn` in `(0,1)` and positive consumption rates `γp, γn`,
defense coefficient `σ` and recruitment `R` for the pulsed model. -/
structure Parameters where
  δp : ℝ
  δn : ℝ
  γp : ℝ
  γn : ℝ
  σ : ℝ
  R : ℝ
  hp : δp ∈ Ioo (0 : ℝ) 1
  hn : δn ∈ Ioo (0 : ℝ) 1
  γp_pos : 0 < γp
  γn_pos : 0 < γn
  σ_pos : 0 < σ
  R_pos : 0 < R

namespace Parameters

variable (m : Parameters)

/-- Per capita consumer multiplier at resource density `n`. -/
def consumerFactor (n : ℝ) : ℝ := m.δp + m.γp * n / (1 + m.σ * n ^ 2)

/-- Per capita resource multiplier at consumer and resource densities `p` and `n`. -/
def resourceFactor (p n : ℝ) : ℝ :=
  m.δn * exp (-(m.γn * p / (1 + m.σ * n ^ 2))) + m.R * exp (-p) / (1 + n)

/-- A reproductive pulse acting on a pair of consumer and resource densities. -/
def step (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * m.consumerFactor x.2, x.2 * m.resourceFactor x.1 x.2)

private lemma survival {n : ℝ} (hn : 0 ≤ n) : m.δp ≤ m.consumerFactor n := by
  have := m.γp_pos
  have := m.σ_pos
  exact le_add_of_nonneg_right (by positivity)

private lemma firstRise (x : ℕ → ℝ × ℝ) (hx : ∀ j, x (j + 1) = m.step (x j))
    (pos : ∀ j, 0 < (x j).1 ∧ 0 < (x j).2) {δ q : ℝ} (hδ : 0 < δ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (shrink : ∀ n, 0 ≤ n → n < δ → m.consumerFactor n ≤ q)
    (rise : ∀ p n, 0 ≤ p → p < δ → 0 ≤ n → n < δ → 1 < m.resourceFactor p n)
    (hp : δ ≤ (x 0).1) (hn : (x 1).2 < δ) (drop : (x 1).2 ≤ (x 0).2) :
    ∃ j : ℕ, (∀ i < j + 1, (x (i + 1)).2 ≤ (x i).2) ∧ (x (j + 1)).2 < (x (j + 2)).2 ∧
      m.δp * δ ≤ (x (j + 1)).1 ∧ (x 1).1 * m.δp ^ j ≤ (x (j + 1)).1 ∧
      (x (j + 1)).1 ≤ (x 1).1 * q ^ j := by
  classical
  have bounds (j : ℕ) (h : ∀ i < j, (x (i + 2)).2 ≤ (x (i + 1)).2) :
      (x (j + 1)).2 < δ ∧ (x 1).1 * m.δp ^ j ≤ (x (j + 1)).1 ∧
        (x (j + 1)).1 ≤ (x 1).1 * q ^ j := by
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      obtain ⟨hs, hl, hu⟩ := ih fun i hi => h i (by omega)
      refine ⟨lt_of_le_of_lt (h j (by omega)) hs, ?_⟩
      rw [hx (j + 1), pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_right hl m.hp.1.le).trans
        (mul_le_mul_of_nonneg_left (m.survival (pos _).2.le) (pos _).1.le),
        (mul_le_mul_of_nonneg_left (shrink _ (pos _).2.le hs) (pos _).1.le).trans
          (mul_le_mul_of_nonneg_right hu hq.1.le)⟩
  have grows (i : ℕ) (h₁ : (x i).1 < δ) (h₂ : (x i).2 < δ) : (x i).2 < (x (i + 1)).2 := by
    rw [hx]
    exact lt_mul_of_one_lt_right (pos i).2 (rise _ _ (pos i).1.le h₁ (pos i).2.le h₂)
  have ex : ∃ j : ℕ, (x (j + 1)).2 < (x (j + 2)).2 := by
    by_contra! h
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul (x 1).1
    rw [mul_zero] at ht
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    obtain ⟨hs, _, hu⟩ := bounds j fun i _ => h i
    exact (h j).not_gt (grows (j + 1) (lt_of_le_of_lt hu hj) hs)
  let j := Nat.find ex
  have prev (i : ℕ) (hi : i < j) : (x (i + 2)).2 ≤ (x (i + 1)).2 :=
    not_lt.mp (Nat.find_min ex hi)
  refine ⟨j, ?_, Nat.find_spec ex, ?_, (bounds j prev).2⟩
  · rintro (_ | i) hi
    · exact drop
    · exact prev i (by omega)
  · have lower : δ ≤ (x j).1 := by
      revert prev
      cases j with
      | zero => exact fun _ => hp
      | succ k =>
        intro prev
        have h := bounds k fun i hi => prev i (by omega)
        exact le_of_not_gt fun hlt => (prev k (by omega)).not_gt (grows _ hlt h.1)
    rw [hx j, mul_comm m.δp]
    exact mul_le_mul lower (m.survival (pos j).2.le) m.hp.1.le (pos j).1.le

private lemma resource_pos (p : ℝ) {n : ℝ} (hn : 0 ≤ n) : 0 < m.resourceFactor p n := by
  have := m.hn.1
  have := m.R_pos
  unfold resourceFactor
  positivity

/-- The consumer multiplier decreases strictly above the defense threshold `σ n² = 1`. -/
theorem consumerFactor_lt {x y : ℝ} (hx : 0 < x) (h : 1 ≤ m.σ * x ^ 2) (hxy : x < y) :
    m.consumerFactor y < m.consumerFactor x := by
  have := m.σ_pos
  have h₁ : 1 < m.σ * x * y := h.trans_lt (by
    rw [pow_two, ← mul_assoc]
    exact mul_lt_mul_of_pos_left hxy (by positivity))
  apply add_lt_add_right
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos m.γp_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h₁))]

private lemma smooth :
    DifferentiableAt ℝ (fun x : ℝ × ℝ => m.consumerFactor x.2) (0, 0) ∧
    DifferentiableAt ℝ (fun x : ℝ × ℝ => m.resourceFactor x.1 x.2) (0, 0) := by
  unfold consumerFactor resourceFactor
  constructor <;> fun_prop (disch := simp)

/-- If `δn + R > 1`, extinction is fixed with a contracting consumer multiplier and an
expanding resource multiplier. Resource alone increases at all small positive densities. -/
theorem extinction_saddle (hr : 1 < m.δn + m.R) :
    m.step (0, 0) = (0, 0) ∧
    HasFDerivAt m.step ((m.δp • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((m.δn + m.R) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) ∧
    m.δp ∈ Ioo (0 : ℝ) 1 ∧ 1 < m.δn + m.R ∧
    ∀ᶠ n in 𝓝[>] (0 : ℝ), n < (m.step (0, n)).2 := by
  obtain ⟨hf, hg⟩ := m.smooth
  refine ⟨by simp [step], ?_, m.hp, hr, ?_⟩
  · unfold step
    simpa [Pi.mul_def, consumerFactor, resourceFactor] using!
      (hasFDerivAt_fst.mul hf.hasFDerivAt).prodMk (hasFDerivAt_snd.mul hg.hasFDerivAt)
  · have hg' : ContinuousAt (m.resourceFactor 0) 0 := by
      unfold resourceFactor
      fun_prop (disch := simp)
    have ht := hg'.continuousWithinAt (s := Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin, ht.eventually_const_lt
      (show 1 < m.resourceFactor 0 0 by simpa [resourceFactor] using hr)] with n hn h
    exact lt_mul_of_one_lt_right hn h

private lemma near_zero (hr : 1 < m.δn + m.R) {q : ℝ} (hq : m.δp < q) :
    ∃ δ > 0, (∀ n, 0 ≤ n → n < δ → m.consumerFactor n ≤ q) ∧
      ∀ p n, 0 ≤ p → p < δ → 0 ≤ n → n < δ → 1 < m.resourceFactor p n := by
  obtain ⟨hf, hg⟩ := m.smooth
  have hf' := hf.continuousAt.tendsto.eventually_lt_const
    (show m.consumerFactor 0 < q by simpa [consumerFactor] using hq)
  have hg' := hg.continuousAt.tendsto.eventually_const_lt
    (show 1 < m.resourceFactor 0 0 by simpa [resourceFactor] using hr)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hf'.and hg')
  refine ⟨δ, hδ, fun n hn hn' => (h (y := (0, n)) ?_).1.le,
    fun p n hp hp' hn hn' => (h (y := (p, n)) ?_).2⟩
  · simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hn] using max_lt hδ hn'
  · simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg hn, abs_of_nonneg hp] using max_lt hp' hn'

private lemma envelope (B : ℝ) : ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 0) ∧
    ∀ p n, 0 ≤ p → 0 ≤ n → n ≤ B → m.resourceFactor p n ≤ f p := by
  have := m.σ_pos
  have ht : Tendsto (fun p : ℝ => m.γn * p / (1 + m.σ * B ^ 2)) atTop atTop :=
    (tendsto_id.const_mul_atTop m.γn_pos).atTop_div_const (by positivity)
  have he := tendsto_exp_neg_atTop_nhds_zero
  have hf := ((he.comp ht).const_mul m.δn).add (he.const_mul m.R)
  rw [mul_zero, mul_zero, zero_add] at hf
  refine ⟨_, hf, fun p n hp hn hB => add_le_add ?_ ?_⟩
  · apply mul_le_mul_of_nonneg_left _ m.hn.1.le
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (mul_nonneg m.γn_pos.le hp) (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hB 2) m.σ_pos.le) _)
  · exact div_le_self (mul_nonneg m.R_pos.le (exp_pos _).le) (by linarith)

private lemma log_bounds {a D L U q : ℝ} (ha : 0 < a) (hD : 0 < D) (hL : 0 < L)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : ℕ, a * m.δp / ε * m.δp ^ j ≤ U → L ≤ D / ε * q ^ j →
      (1 / 2 : ℝ) * (log ε / log m.δp) ≤ (j : ℝ) + 1 ∧
      (j : ℝ) + 1 ≤ (2 * log m.δp / log q) * (log ε / log m.δp) := by
  have hd := m.hp.1
  have h₁ := log_neg hd m.hp.2
  have h₂ := log_neg hq.1 hq.2
  filter_upwards [self_mem_nhdsWithin,
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (2 * (log a - log U))),
    tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (log L - log D + log q))]
    with ε hε hlo hhi
  change 0 < ε at hε
  intro j low high
  have hl := log_le_log (by positivity) low
  have hu := log_le_log hL high
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) hε.ne',
    log_mul ha.ne' hd.ne', log_pow] at hl
  rw [log_mul (by positivity) (pow_ne_zero _ hq.1.ne'), log_div hD.ne' hε.ne', log_pow] at hu
  constructor
  · rw [← mul_div_assoc, div_le_iff_of_neg h₁]
    linarith only [hl, hlo]
  · rw [show 2 * log m.δp / log q * (log ε / log m.δp) = 2 * log ε / log q by
      field_simp [h₁.ne, h₂.ne], le_div_iff_of_neg h₂]
    linarith only [hu, hhi]

/-- Suppose `δn + R > 1`. As `ε` decreases to zero, start consumers between `a/ε` and
`A/ε`, and resources between `b` and `B`, with fixed positive bounds. The first pulse sends
the resource density to zero in the limit. The first strict increase is from pulse `M` to
`M + 1`, where `M` lies between positive multiples of `log ε / log δp` and the consumer
density at `M` stays between positive constants independent of `ε`.

Page credit: Arroyo-Esquivel, Hastings and Baskett, *Characterizing long transients in
consumer-resource systems with group defense and discrete reproductive pulses* (2022),
Theorem 1 and Eq. (7) (not read; unverified). The two-sided bounds are derived here. -/
theorem first_rebound (hr : 1 < m.δn + m.R) (x : ℝ → ℝ × ℝ) {a A b B : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (init : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (x ε).1 ∈ Icc (a / ε) (A / ε) ∧ (x ε).2 ∈ Icc b B) :
    Tendsto (fun ε => (m.step (x ε)).2) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∃ c C L U : ℝ, 0 < c ∧ 0 < C ∧ 0 < L ∧ 0 < U ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ M : ℕ, 1 ≤ M ∧ (∀ i < M, (m.step^[i + 1] (x ε)).2 ≤ (m.step^[i] (x ε)).2) ∧
        (m.step^[M] (x ε)).2 < (m.step^[M + 1] (x ε)).2 ∧
        c * (log ε / log m.δp) ≤ M ∧ (M : ℝ) ≤ C * (log ε / log m.δp) ∧
        (m.step^[M] (x ε)).1 ∈ Icc L U := by
  have hP : Tendsto (fun ε => (x ε).1) (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)
    filter_upwards [init] with ε h using (div_eq_mul_inv a ε) ▸ h.1.1
  obtain ⟨f, hf, bound⟩ := m.envelope B
  have collapse : Tendsto (fun ε => (m.step (x ε)).2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (hf.comp hP).const_mul B
    rw [mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [init] with ε h
      have hn := hb.trans_le h.2.1
      exact mul_nonneg hn.le (m.resource_pos _ hn.le).le
    · filter_upwards [init, hP.eventually (eventually_ge_atTop 0)] with ε h hp
      have hn := hb.trans_le h.2.1
      exact mul_le_mul h.2.2 (bound _ _ hp hn.le h.2.2) (m.resource_pos _ hn.le).le
        (hn.le.trans h.2.2)
  obtain ⟨q, hdq, hq⟩ := exists_between m.hp.2
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨m.hp.1.trans hdq, hq⟩
  obtain ⟨δ, hδ, shrink, rise⟩ := m.near_zero hr hdq
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hf.eventually_lt_const zero_lt_one)
  have hL := mul_pos m.hp.1 hδ
  have hC := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg zero_lt_two (log_neg m.hp.1 m.hp.2))
    (log_neg hq'.1 hq)
  refine ⟨collapse, 1 / 2, _, _, max 1 U, by norm_num, hC, hL, lt_max_of_lt_left zero_lt_one, ?_⟩
  obtain ⟨e, he, h⟩ := (eventually_mem_nhdsWithin.and init).exists
  change 0 < e at he
  have hA := (div_le_div_iff_of_pos_right he).mp (h.1.1.trans h.1.2)
  have hB := hb.trans_le (h.2.1.trans h.2.2)
  have hD := mul_pos (ha.trans_le hA) (add_pos m.hp.1 (mul_pos m.γp_pos hB))
  filter_upwards [init, hP.eventually (eventually_ge_atTop δ), collapse.eventually_lt_const hδ,
    collapse.eventually_lt_const hb, m.log_bounds (U := max 1 U) ha hD hL hq',
    self_mem_nhdsWithin] with ε h hp hn hd logs hε
  change 0 < ε at hε
  let y (i : ℕ) := m.step^[i] (x ε)
  have hy (i : ℕ) : y (i + 1) = m.step (y i) := Function.iterate_succ_apply' _ _ _
  have pos (i : ℕ) : 0 < (y i).1 ∧ 0 < (y i).2 := by
    induction i with
    | zero => exact ⟨hδ.trans_le hp, hb.trans_le h.2.1⟩
    | succ i ih =>
      rw [hy]
      exact ⟨mul_pos ih.1 (m.hp.1.trans_le (m.survival ih.2.le)),
        mul_pos ih.2 (m.resource_pos _ ih.2.le)⟩
  obtain ⟨j, prev, grows, low, hl, hu⟩ :=
    m.firstRise y hy pos hδ hq' shrink rise hp hn (hd.le.trans h.2.1)
  have res (i : ℕ) (hi : i ≤ j + 1) : (y i).2 ≤ B := by
    induction i with
    | zero => exact h.2.2
    | succ i ih => exact (prev i hi).trans (ih (by omega))
  have top : (y (j + 1)).1 ≤ max 1 U := by
    by_contra! hgt
    have hlt := (bound _ _ (pos (j + 1)).1.le (pos _).2.le (res _ le_rfl)).trans_lt
      (hU _ ((le_max_right _ _).trans hgt.le))
    rw [hy (j + 1)] at grows
    exact grows.not_ge (mul_le_of_le_one_right (pos _).2.le hlt.le)
  have h₁ : a * m.δp / ε ≤ (y 1).1 := by
    rw [mul_div_right_comm]
    exact mul_le_mul h.1.1 (m.survival (pos 0).2.le) m.hp.1.le (pos 0).1.le
  have h₂ : (y 1).1 ≤ A * (m.δp + m.γp * B) / ε := by
    rw [mul_div_right_comm]
    have := m.σ_pos
    apply mul_le_mul h.1.2 _ (m.hp.1.trans_le (m.survival (pos 0).2.le)).le
      ((pos 0).1.le.trans h.1.2)
    exact add_le_add_right ((div_le_self (mul_nonneg m.γp_pos.le (pos 0).2.le)
      (le_add_of_nonneg_right (by positivity))).trans
        (mul_le_mul_of_nonneg_left h.2.2 m.γp_pos.le)) _
  obtain ⟨hlo, hhi⟩ := logs j
    ((mul_le_mul_of_nonneg_right h₁ (pow_nonneg m.hp.1.le j)).trans (hl.trans top))
    (low.trans (hu.trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hq'.1.le j))))
  exact ⟨j + 1, by omega, prev, grows, by simpa using hlo, by simpa using hhi, low, top⟩

end Parameters

end Domains.Biology.PopulationDynamics.PulsedConsumerResource
