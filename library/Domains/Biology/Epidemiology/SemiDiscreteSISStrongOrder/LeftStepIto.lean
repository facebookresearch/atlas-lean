/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.ItoBasic
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.LeftStep
public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.MartingaleIncrements

/-!
# Left-point Itô sums of a bounded function of a continuous adapted process

Let `B` be a pre-Brownian motion adapted to `F` such that, for `s ≤ t`, the increment `B t - B s` is
independent of `F s`. Let `X` be adapted with continuous paths and `g` continuous and bounded. The
left-point Itô sums `∑_k g (X (t_k)) (B t_{k+1} - B t_k)` on the uniform partitions of `[0, t]`,
which are the elementary Itô integrals of `ElementaryIntegrand.leftPoint`, converge in `L²` to the
Itô integral of `g (X)` (`tendsto_eLpNorm_itoIntegral_leftPoint`). The remainder
`N = ∫ g (X) dB - ∫ S_n dB` of the left-point step process `S_n` is a square-integrable martingale
whose second moment at time `t` tends to `0` (`martingale_remainder`, `memLp_remainder`,
`tendsto_integral_remainder_sq`). For weights bounded by `L` and known at the left end points, the
weighted sum of its increments has second moment at most `L²` times that second moment
(`integral_remainder_sq_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- The elementary Itô integral against `B`, up to any time `s`, of the left-point integrand of
`g (X)`. (`ElementaryIntegrand.itoIntegral_leftPoint` is the case `X = B`, `s = t`.) -/
theorem itoIntegral_leftPoint_at {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    (ElementaryIntegrand.leftPoint F hX hg hgC t n).itoIntegral B s ω = ∑ k ∈ Finset.range n,
      g (X (t * k / n) ω) * (B (min (t * (k + 1) / n) s) ω - B (min (t * k / n) s) ω) := by
  refine (Fin.sum_univ_eq_sum_range (fun k ↦ g (X (t * (k : ℕ) / n) ω) *
    (B (min (t * ((k + 1 : ℕ) : ℝ≥0) / n) s) ω - B (min (t * (k : ℕ) / n) s) ω)) n).trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

/-- **Increments of the left-point elementary integral.** Between consecutive grid points the
elementary Itô integral of the left-point integrand of `g (X)` grows by
`g (X (t_k)) (B t_{k+1} - B t_k)`. -/
theorem itoIntegral_leftPoint_sub {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0) {n k : ℕ} (hk : k < n) (ω : Ω) :
    (ElementaryIntegrand.leftPoint F hX hg hgC t n).itoIntegral B (t * (k + 1) / n) ω -
      (ElementaryIntegrand.leftPoint F hX hg hgC t n).itoIntegral B (t * k / n) ω =
      g (X (t * k / n) ω) * (B (t * (k + 1) / n) ω - B (t * k / n) ω) := by
  have hm {i j : ℕ} (h : i ≤ j) : t * (i : ℝ≥0) / n ≤ t * (j : ℝ≥0) / n :=
    partition_monotone t n h
  rw [itoIntegral_leftPoint_at, itoIntegral_leftPoint_at, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single k]
  · have h1 := hm k.le_succ
    push_cast at h1
    rw [min_self, min_eq_left h1, min_eq_right h1, min_self, sub_self, mul_zero, sub_zero]
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with h | h
    · -- `i < k`: both terms are the full increment
      have h1 := hm (Nat.succ_le_of_lt h)
      have h2 := hm (Nat.succ_le_succ h.le)
      have h3 := hm (h.le.trans k.le_succ)
      push_cast at h1 h2 h3
      rw [min_eq_left h2, min_eq_left h3, min_eq_left h1, min_eq_left (hm h.le), sub_self]
    · -- `k < i`: both terms vanish
      have h1 := hm (Nat.succ_le_of_lt h)
      have h2 := hm (Nat.succ_le_succ h.le)
      have h3 := hm (h.le.trans i.le_succ)
      push_cast at h1 h2 h3
      rw [min_eq_right h2, min_eq_right h1, min_eq_right h3, min_eq_right (hm h.le)]
      ring
  · exact fun h ↦ absurd (Finset.mem_range.2 hk) h

variable [IsProbabilityMeasure P]

/-- **Left-point Itô sums converge in `L²`.** Let `B` be a pre-Brownian motion adapted to `F` with
`B t - B s` independent of `F s` for `s ≤ t`. For an adapted `X` with continuous paths and a
continuous `g` bounded by `C`, the elementary Itô integrals with respect to `B` at time `t` of the
left-point integrands of `g (X)` converge in `L²` to the Itô integral of `g (X)`. -/
theorem tendsto_eLpNorm_itoIntegral_leftPoint (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) (hXc : ∀ ω, Continuous fun u ↦ X u ω)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm
      ((ElementaryIntegrand.leftPoint F hX hg.measurable hgC t n).itoIntegral B t -
        itoIntegral P F B (fun u ω ↦ g (X u ω)) t) 2 P) atTop (𝓝 0) := by
  have hXm := ProbabilityTheory.IsProgressive.measurable_toNNReal
    (isProgressive_of_continuous hX hXc)
  have hgX : Measurable fun p : ℝ × Ω ↦ g (X p.1.toNNReal p.2) := hg.measurable.comp hXm
  have hK : Tendsto (fun n ↦ integrandDist P
      (ElementaryIntegrand.leftPoint F hX hg.measurable hgC t n).toProcess
        (fun u ω ↦ g (X u ω)) t) atTop (𝓝 0) := by
    simp only [ElementaryIntegrand.toProcess_leftPoint]
    exact tendsto_integrandDist_leftPointProcess hXm hXc hg hgC t
  have hlim := tendsto_toL2_itoIntegral hB hBF hInd
    (measurable_restrictIoc (H := fun u ω ↦ g (X u ω)) hgX t) hK
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  refine hlim.congr' (Eventually.of_forall fun n ↦ eLpNorm_congr_ae ?_)
  have hm :=
    (ElementaryIntegrand.leftPoint F hX hg.measurable hgC t n).memLp_itoIntegral hB t
  simp only [toL2, hm, ↓reduceDIte]
  filter_upwards [hm.coeFn_toLp, itoIntegral_ae_eq P F B (fun u ω ↦ g (X u ω)) t] with ω h1 h2
  simp only [Pi.sub_apply, h1, h2]

/-- The remainder `∫_0^s g (X) dB - ∫_0^s S_n dB` of the left-point step process `S_n` of `g (X)` on
the uniform partition of `[0, t]` into `n` cells. -/
noncomputable def remainder (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  itoIntegral P F B (fun u ω ↦ g (X u ω)) s ω - itoIntegral P F B (leftPointProcess g X t n) s ω

theorem martingale_remainder (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) (hXc : ∀ ω, Continuous fun u ↦ X u ω)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0) (n : ℕ) :
    Martingale (remainder P F B g X t n) F P := by
  have hgp := isProgressive_of_continuous (adapted_comp hX hg) fun ω ↦ hg.comp (hXc ω)
  have h1 := martingale_itoIntegral hB hBF hInd (H := fun u ω ↦ g (X u ω)) fun s ↦
    isItoApproximable_of_isProgressive hgp s (energy_ne_top_of_bounded (fun _ _ ↦ hgC _) s)
  have h2 := martingale_itoIntegral hB hBF hInd (H := leftPointProcess g X t n) fun s ↦ by
    rw [← ElementaryIntegrand.toProcess_leftPoint F hX hg.measurable hgC t n]
    exact isItoApproximable_toProcess P _ s
  exact h1.sub h2

omit [IsProbabilityMeasure P] in
theorem memLp_remainder (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (s : ℝ≥0) :
    MemLp (remainder P F B g X t n s) 2 P :=
  (memLp_itoIntegral P F B _ s).sub (memLp_itoIntegral P F B _ s)

/-- **Weighted increments of the remainder.** Let `B` be a pre-Brownian motion adapted to `F` with
`B t - B s` independent of `F s` for `s ≤ t`, let `X` be adapted with continuous paths, and let `g`
be continuous and bounded. For `n ≥ 1` and weights `w k` that are `F (t k / n)`-measurable and
bounded by `L`, the remainder `N` on the partition into `n` cells satisfies
`E[(∑_{k < n} w k ΔN_k)²] ≤ L² E[N_t²]`. -/
theorem integral_remainder_sq_le (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) (hXc : ∀ ω, Continuous fun u ↦ X u ω)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0)
    {n : ℕ} (hn : 0 < n) (w : ℕ → Ω → ℝ)
    (hw : ∀ k : ℕ, StronglyMeasurable[F (t * k / n)] (w k)) {L : ℝ}
    (hwL : ∀ k ω, |w k ω| ≤ L) :
    ∫ ω, (∑ k ∈ Finset.range n, w k ω * (remainder P F B g X t n (t * (k + 1) / n) ω -
      remainder P F B g X t n (t * k / n) ω)) ^ 2 ∂P ≤
        L ^ 2 * ∫ ω, remainder P F B g X t n t ω ^ 2 ∂P := by
  have hN := martingale_remainder hB hBF hInd hX hXc hg hgC t n
  have hN2 := memLp_remainder P F B g X t n
  have h := integral_sum_weight_increment_sq_le hN hN2 (fun k : ℕ ↦ t * k / n)
    (partition_monotone t n) w hw hwL n
  have htn : t * (n : ℝ≥0) / n = t := by
    rw [mul_div_assoc, div_self (by exact_mod_cast hn.ne'), mul_one]
  have h0 : t * ((0 : ℕ) : ℝ≥0) / n = 0 := by simp
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [htn, h0] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg L))
  exact integral_increment_sq_le hN hN2 (zero_le : (0 : ℝ≥0) ≤ t)

/-- **The remainder vanishes in `L²`.** Let `B` be a pre-Brownian motion adapted to `F` with
`B t - B s` independent of `F s` for `s ≤ t`, let `X` be adapted with continuous paths, and let `g`
be continuous and bounded. The remainder `N` on the partition into `n` cells satisfies
`E[N_t²] → 0` as `n → ∞`. -/
theorem tendsto_integral_remainder_sq (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) (hXc : ∀ ω, Continuous fun u ↦ X u ω)
    {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0) :
    Tendsto (fun n ↦ ∫ ω, remainder P F B g X t n t ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hA := tendsto_eLpNorm_itoIntegral_leftPoint hB hBF hInd hX hXc hg hgC t
  have heq (n : ℕ) : eLpNorm (remainder P F B g X t n t) 2 P =
      eLpNorm ((ElementaryIntegrand.leftPoint F hX hg.measurable hgC t n).itoIntegral B t -
        itoIntegral P F B (fun u ω ↦ g (X u ω)) t) 2 P := by
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    have h := itoIntegral_toProcess_ae_eq hB hBF hInd
      (ElementaryIntegrand.leftPoint F hX hg.measurable hgC t n) t
    rw [ElementaryIntegrand.toProcess_leftPoint] at h
    filter_upwards [h] with ω hω
    simp only [remainder, Pi.neg_apply, Pi.sub_apply, hω]
    ring
  have hsq (n : ℕ) : ∫ ω, remainder P F B g X t n t ω ^ 2 ∂P =
      (eLpNorm (remainder P F B g X t n t) 2 P).toReal ^ 2 := by
    have hm := memLp_remainder P F B g X t n t
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (integral_nonneg fun ω ↦ sq_nonneg _)]
    norm_num
  simp_rw [hsq, heq]
  have h0 : Tendsto (fun n ↦ (eLpNorm
      ((ElementaryIntegrand.leftPoint F hX hg.measurable hgC t n).itoIntegral B t -
        itoIntegral P F B (fun u ω ↦ g (X u ω)) t) 2 P).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    simpa only [Function.comp_def, ENNReal.toReal_zero] using this
  simpa using h0.pow 2

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
