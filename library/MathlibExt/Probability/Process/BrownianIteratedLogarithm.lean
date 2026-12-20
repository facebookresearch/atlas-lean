/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.LawIteratedLogarithm
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB

/-!
# The Brownian law of the iterated logarithm

The integer increments obey the random-walk law. Reflection controls the oscillations between
successive integers: the square of the maximum over a unit interval has an integrable common law.
The resulting summable tails do not require independence between these maxima. The argument at
infinity only uses continuity at positive times, so it also applies to the time-inverted process.
-/

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal ProbabilityTheory

open MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal

namespace ProbabilityTheory.BrownianLIL

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def scale (t : ℝ) := √(2 * t * log (log t))

private lemma integer_lil (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦ B n ω / scale n) atTop = 1 := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X (n : ℕ) := B (n + 1 : ℕ) - B n
  have hl (n : ℕ) : HasLaw (X n) (gaussianReal 0 1) P := by
    simpa only [X, Nat.cast_add, Nat.cast_one, Pi.sub_def] using (hB.shift n).hasLaw_eval 1
  have h := MathlibExt.Probability.LawIteratedLogarithmWanted.law_of_the_iterated_logarithm_of_memLp
    X (fun n ↦ (hm _).sub (hm _)) (hB.hasIndepIncrements.nat (t := fun n : ℕ ↦ (n : ℝ≥0))
      (fun _ _ h ↦ Nat.cast_le.mpr h)) (fun i ↦ (hl i).identDistrib (hl 0))
      (hl 0).hasGaussianLaw.memLp_two (by rw [(hl 0).integral_eq, integral_id_gaussianReal])
      (by rw [(hl 0).variance_eq, variance_id_gaussianReal, NNReal.coe_one])
  filter_upwards [h, hB.eval_zero_ae_eq_zero] with ω hω h0
  have htel (n : ℕ) : ∑ i ∈ Finset.range n, X i ω = B n ω := by
    simpa [X, h0] using Finset.sum_range_sub (fun i : ℕ ↦ B i ω) n
  simpa only [htel, scale] using hω.1

private abbrev K := Icc (0 : ℝ≥0) 1

private lemma unit_deviation (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω t, 0 < t → ContinuousAt (B · ω) t) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ s : K, B (n + s) ω - B n ω ≤ √(n : ℝ) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let r (n : ℕ) : ℝ≥0 := max 1 n
  let D (n : ℕ) (s : ℝ≥0) (ω : Ω) := B (r n + s) ω - B (r n) ω
  let S (n : ℕ) (ω : Ω) := ⨆ s : K, D n s ω
  have hdm (n : ℕ) (s) : Measurable (D n s) := (hm _).sub (hm _)
  have hdc (n : ℕ) (ω) : Continuous (D n · ω) := by
    apply continuous_iff_continuousAt.2; intro t
    have hp : 0 < r n + t := by dsimp [r]; positivity
    have hs : ContinuousAt (fun u : ℝ≥0 ↦ r n + u) t :=
      (continuous_const.add continuous_id).continuousAt
    exact ((hc ω _ hp).comp hs).sub continuousAt_const
  have hl (n : ℕ) : HasLaw (D n 1) (gaussianReal 0 1) P := (hB.shift (r n)).hasLaw_eval 1
  have hmap (n : ℕ) := map_iSup_eq_map_abs
    (show IsBrownianReal (D n) P from ⟨hB.shift _, ae_of_all _ (hdc n)⟩) (hdm n) (hdc n)
    (t := 1) one_pos
  have hsm (n : ℕ) : Measurable (S n) := by
    obtain ⟨T, hcT, hdT⟩ := TopologicalSpace.exists_countable_dense K
    have : Countable T := hcT.to_subtype
    have he : S n = fun ω ↦ ⨆ s : T, D n s.val ω := funext fun ω ↦
      (hdT.ciSup' (f := fun s : K ↦ D n s ω) ((hdc n ω).comp continuous_subtype_val)).symm
    exact he ▸ Measurable.iSup (fun s : T ↦ hdm n s.val)
  let μ := gaussianReal 0 1
  have hlS (n : ℕ) : HasLaw (S n) (μ.map (abs : ℝ → ℝ)) P := by
    refine ⟨(hsm n).aemeasurable, ?_⟩
    dsimp only [μ]
    rw [show P.map (S n) = _ from hmap n, ← (hl n).map_eq,
      Measure.map_map continuous_abs.measurable (hdm n 1)]; rfl
  let E (n : ℕ) := {ω | ↑n < (S n ω) ^ 2}
  have he (n : ℕ) : P (E n) = μ {z : ℝ | (n : ℝ) < z ^ 2} := by
    rw [(hlS n).measure_eq (p := fun z : ℝ ↦ (n : ℝ) < z ^ 2) (by measurability),
      Measure.map_apply continuous_abs.measurable (by measurability)]; simp [preimage, sq_abs]
  have hsum : ∑' n, P (E n) < ∞ := by
    simp_rw [he]; let : MeasureSpace ℝ := ⟨μ⟩
    have : IsProbabilityMeasure (volume : Measure ℝ) :=
      (inferInstance : IsProbabilityMeasure (gaussianReal 0 1))
    exact tsum_prob_mem_Ioi_lt_top (IsGaussian.hasGaussianLaw_id (μ := μ)).memLp_two.integrable_sq
      (fun x ↦ sq_nonneg x)
  filter_upwards [ae_eventually_notMem hsum.ne] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1 s
  have hr : r n = n := max_eq_right (by exact_mod_cast hn1)
  have hb : BddAbove (range (fun s : K ↦ D n s ω)) :=
    (isCompact_range ((hdc n ω).comp continuous_subtype_val)).bddAbove
  have hs : D n s ω ≤ S n ω := le_ciSup hb s
  have hsq : (S n ω) ^ 2 ≤ (n : ℝ) := le_of_not_gt hn
  simpa only [D, hr] using hs.trans (Real.le_sqrt_of_sq_le hsq)

private lemma interpolate {w : ℝ≥0 → ℝ} (hl : limsup (fun n : ℕ ↦ w n / scale n) atTop = 1)
    (ho : ∀ᶠ n : ℕ in atTop, ∀ s : K, w (n + s) - w n ≤ √(n : ℝ)) :
    limsup (fun t : ℝ≥0 ↦ w t / scale t) atTop = 1 := by
  let z (t : ℝ≥0) := w t / scale t
  let u (n : ℕ) := z n
  have hl' : limsup u atTop = 1 := by simpa [u, z] using hl
  have hub : atTop.IsBoundedUnder (· ≤ ·) u := by
    by_contra h; linarith [Real.limsup_of_not_isBoundedUnder h]
  have huc : atTop.IsCoboundedUnder (· ≤ ·) u := by
    by_contra h; linarith [Real.limsup_of_not_isCoboundedUnder h]
  have hfreq (y : ℝ) (hy : y < 1) : ∃ᶠ t in atTop, y < z t :=
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).frequently
      (frequently_lt_of_lt_limsup huc (hl' ▸ hy))
  have hup (c : ℝ) (hc : 1 < c) : ∀ᶠ t in atTop, z t < c := by
    let ε := (c - 1) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hU := eventually_lt_of_limsup_lt (u := u)
      (show limsup u atTop < 1 + ε by rw [hl']; linarith) hub
    have hlogs := tendsto_log_atTop.comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hroot := tendsto_sqrt_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 hlogs)
    have hfloor : Tendsto (fun t : ℝ≥0 ↦ ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
    filter_upwards [hfloor.eventually ho, hfloor.eventually hU,
      hfloor.eventually (eventually_ge_atTop 2), hfloor.eventually (hlogs.eventually_gt_atTop 0),
      hfloor.eventually (hroot.eventually_gt_atTop ε⁻¹)]
      with t hosc hu hn hlog hroot'
    let n := ⌊t⌋₊
    have hnt : (n : ℝ≥0) ≤ t := Nat.floor_le zero_le
    have hnt' : (n : ℝ) ≤ t := by exact_mod_cast hnt
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
    have ht : t - (n : ℝ≥0) ≤ 1 :=
      (tsub_le_iff_right).2 (by simpa [add_comm] using (Nat.lt_floor_add_one t).le)
    have hh := hosc ⟨t - n, zero_le, ht⟩
    change w ((n : ℝ≥0) + (t - n)) - w n ≤ √(n : ℝ) at hh
    rw [add_tsub_cancel_of_le hnt] at hh
    change 0 < log (log (n : ℝ)) at hlog
    change ε⁻¹ < √(2 * log (log (n : ℝ))) at hroot'
    have hm : scale n ≤ scale t := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (by gcongr) (log_le_log (log_pos hn') (log_le_log (by linarith) hnt'))
        hlog.le (by positivity)
    have hp : 0 < scale n := by dsimp [scale]; positivity
    have hr : √(n : ℝ) ≤ ε * scale n := by
      have heq : scale n = √(n : ℝ) * √(2 * log (log (n : ℝ))) := by
        dsimp [scale]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      rw [heq]; have he := (inv_lt_iff_one_lt_mul₀ hε).mp hroot'
      nlinarith [mul_le_mul_of_nonneg_right he.le (Real.sqrt_nonneg (n : ℝ))]
    change w n / scale (n : ℝ≥0) < 1 + ε at hu
    simp only [NNReal.coe_natCast] at hu
    apply (div_lt_iff₀ (hp.trans_le hm)).2
    have hz := (div_lt_iff₀ hp).1 hu
    have hconst : 1 + 2 * ε < c := by dsimp [ε]; linarith
    nlinarith [mul_lt_mul_of_pos_right hconst hp,
      mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ c)]
  have hzb : atTop.IsBoundedUnder (· ≤ ·) z := ⟨2, (hup 2 (by norm_num)).mono (fun _ h ↦ h.le)⟩
  have hzc := IsCoboundedUnder.of_frequently_ge ((hfreq 0 zero_lt_one).mono fun _ h ↦ h.le)
  exact le_antisymm ((limsup_le_iff hzc hzb).2 hup) ((le_limsup_iff hzc hzb).2 hfreq)

private lemma upper_regular (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω t, 0 < t → ContinuousAt (B · ω) t) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / scale t) atTop = 1 := by
  filter_upwards [integer_lil hB hm, unit_deviation hB hm hc] with ω hl ho
  exact interpolate hl ho

private lemma upper (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, ∀ t, 0 < t → ContinuousAt (B · ω) t) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / scale t) atTop = 1 := by
  obtain ⟨s, hs, _, hsc⟩ := hc.exists_measurable_mem
  let D (t : ℝ≥0) := s.indicator (B t)
  have he : ∀ᵐ ω ∂P, ∀ t, D t ω = B t ω :=
    (show ∀ᵐ ω ∂P, ω ∈ s from hs).mono fun ω hw t ↦ indicator_of_mem hw _
  have hd (ω t) (ht : 0 < t) : ContinuousAt (D · ω) t := by
    by_cases hw : ω ∈ s
    · simpa only [D, indicator_of_mem hw] using hsc ω hw t ht
    · simpa only [D, indicator_of_notMem hw] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 ↦ (0 : ℝ)) t)
  have hD := hB.congr (C := D) (fun t ↦ he.mono fun _ h ↦ (h t).symm)
  let D' (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) := D t ω
  have hm (t) : Measurable (D' t) := (hD.aemeasurable t).nullMeasurable.measurable'
  have hD' : IsPreBrownianReal D' P.completion := by
    constructor; intro I
    have h := hD.hasLaw I
    have hi : Measurable (fun ω : NullMeasurableSpace Ω P ↦ I.restrict (D' · ω)) :=
      h.aemeasurable.nullMeasurable.measurable'
    refine ⟨hi.aemeasurable, Measure.ext fun U hU ↦ ?_⟩
    rw [Measure.map_apply hi hU, ← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hU]
    rfl
  have h := upper_regular hD' hm hd
  change ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ D t ω / scale t) atTop = 1 at h
  filter_upwards [h, he] with ω hw heq; simpa only [heq] using hw

private lemma both (hB : IsPreBrownianReal B P)
    (hc : ∀ᵐ ω ∂P, ∀ t, 0 < t → ContinuousAt (B · ω) t) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / scale t) atTop = 1 ∧
      liminf (fun t : ℝ≥0 ↦ B t ω / scale t) atTop = -1 := by
  have hn := upper hB.neg (hc.mono fun ω hω t ht ↦ (hω t ht).neg)
  filter_upwards [upper hB hc, hn] with ω hp hm
  let v (t : ℝ≥0) := -(B t ω / scale t)
  have hv : limsup v atTop = 1 := by simpa only [Pi.neg_apply, neg_div, v] using hm
  have hb : atTop.IsBoundedUnder (· ≤ ·) v := by
    by_contra h; linarith [Real.limsup_of_not_isBoundedUnder h]
  have hcob : atTop.IsCoboundedUnder (· ≤ ·) v := by
    by_contra h; linarith [Real.limsup_of_not_isCoboundedUnder h]
  have anti : Antitone (fun x : ℝ ↦ -x) := fun _ _ h ↦ neg_le_neg h
  have eq := anti.map_limsup_of_continuousAt v continuousAt_neg hb hcob
  rw [hv] at eq
  exact ⟨hp, by simpa only [v, Function.comp_def, neg_neg] using eq.symm⟩

/-- **Brownian law of the iterated logarithm at infinity.** Let $B$ be standard real Brownian
motion from zero. Almost surely, over all real times $t\to\infty$, the upper and lower limits
of $B_t/\sqrt{2t\log\log t}$ are $1$ and $-1$, respectively.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Theorem 8.5.1, pp. 416–418](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424);
the lower limit is the symmetric form of the stated upper limit. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.iteratedLogarithm_atTop
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / √(2 * (t : ℝ) * log (log t))) atTop = 1 ∧
      liminf (fun t : ℝ≥0 ↦ B t ω / √(2 * (t : ℝ) * log (log t))) atTop = -1 :=
  both hB.toIsPreBrownianReal (hB.cont.mono fun _ hω _ _ ↦ hω.continuousAt)

private lemma small (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦ B t ω / √(2 * (t : ℝ) * log (log (t : ℝ)⁻¹))) (𝓝[>] 0) = 1 ∧
      liminf (fun t : ℝ≥0 ↦ B t ω / √(2 * (t : ℝ) * log (log (t : ℝ)⁻¹))) (𝓝[>] 0) = -1 := by
  let C (t : ℝ≥0) (ω : Ω) := (t : ℝ) * B (1 / t) ω
  have hC : IsPreBrownianReal C P := hB.toIsPreBrownianReal.inv
  have hc : ∀ᵐ ω ∂P, ∀ t, 0 < t → ContinuousAt (C · ω) t := by
    filter_upwards [hB.cont] with ω hw t ht
    dsimp [C]; exact NNReal.continuous_coe.continuousAt.mul
      (hw.continuousAt.comp (continuousAt_const.div continuousAt_id ht.ne'))
  filter_upwards [both hC hc] with ω hω
  let g (t : ℝ≥0) := B t ω / √(2 * (t : ℝ) * log (log (t : ℝ)⁻¹))
  have hg : (fun t : ℝ≥0 ↦ C t ω / scale t) =ᶠ[atTop] g ∘ Inv.inv := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have htr : (0 : ℝ) < t := ht
    simp only [Function.comp_apply, g, C, scale, NNReal.coe_inv, inv_inv, one_div]
    have he : 2 * (t : ℝ)⁻¹ * log (log t) = (2 * (t : ℝ) * log (log t)) / (t : ℝ)^2 := by
      field_simp
    rw [he, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq htr.le, div_div_eq_mul_div]; ring
  have hm : map (Inv.inv : ℝ≥0 → ℝ≥0) atTop = 𝓝[>] 0 := inv_atTop₀
  rw [limsup_congr hg, liminf_congr hg, limsup_comp, liminf_comp, hm] at hω
  exact hω

/-- **Local Brownian law of the iterated logarithm.** Let $B$ be standard real Brownian motion
from zero. For each fixed deterministic $s\ge0$, almost surely the upper and lower limits of
$(B_{s+h}-B_s)/\sqrt{2h\log\log(1/h)}$ as $h\downarrow0$ are $1$ and $-1$, respectively.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[Theorem 8.5.1, pp. 416–418](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424)
and [Theorem 7.2.6, p. 363](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=371);
the statement at each fixed time follows from the large-time law by time inversion,
symmetry, and stationary increments. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.iteratedLogarithm_right
    (hB : IsBrownianReal B P) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, limsup (fun h : ℝ≥0 ↦ (B (s + h) ω - B s ω) /
        √(2 * (h : ℝ) * log (log (h : ℝ)⁻¹))) (𝓝[>] 0) = 1 ∧
      liminf (fun h : ℝ≥0 ↦ (B (s + h) ω - B s ω) /
        √(2 * (h : ℝ) * log (log (h : ℝ)⁻¹))) (𝓝[>] 0) = -1 :=
  small (hB.shift s)

end ProbabilityTheory.BrownianLIL
