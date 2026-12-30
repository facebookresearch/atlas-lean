/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.MaximumDomainOfAttraction
public import MathlibExt.Probability.Distributions.GeneralizedPareto
public import MathlibExt.Probability.Distributions.GeneralizedExtremeValue
public import MathlibExt.Probability.Distributions.ThresholdExcessBlockTail
public import MathlibExt.Probability.BlockMaximaAndThresholdExcesses
public import MathlibExt.Probability.Quantile
public import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.ThresholdExcess
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold excesses and return probabilities

Choose the block index by rounding down the reciprocal crossing probability. The maximum
law controls the tail at fixed normalized cutoffs. Monotonicity then permits a moving cutoff,
even for a parent distribution with atoms.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology
open WantedExt.Probability WantedExt.Probability.GeneralizedPareto
open WantedExt.Probability.BlockMaximaAndThresholdExcesses

namespace MathlibExt.Probability.ThresholdExcess

noncomputable section

/-- The CDF equations of `generalizedExtremeValueDistribution` at location `μ`, scale `σ`
and shape `ξ`, including the endpoint values. The scale is required positive separately. -/
@[expose] public def IsGEV (H : StieltjesFunction ℝ) (μ σ ξ : ℝ) : Prop :=
  ∀ x : ℝ, let z := (x - μ) / σ
    (ξ ≠ 0 → 0 < 1 + ξ * z → H x = exp (-((1 + ξ * z) ^ (-1 / ξ)))) ∧
    (ξ = 0 → H x = gumbelCDF μ σ x) ∧
    (0 < ξ → z ≤ -1 / ξ → H x = 0) ∧ (ξ < 0 → -1 / ξ ≤ z → H x = 1)

-- On and to the right of zero this is the survival function at scale one.
private def tail (ξ x : ℝ) : ℝ :=
  if ξ = 0 then exp (-x) else max (1 + ξ * x) 0 ^ (-1 / ξ)

private lemma tail_cont {ξ x : ℝ} (hx : 0 < 1 + ξ * x ∨ ξ < 0) :
    ContinuousAt (tail ξ) x := by
  unfold tail
  by_cases h : ξ = 0
  · simp only [ite_eq_left h]
    fun_prop
  simp only [ite_eq_right h]
  apply ContinuousAt.rpow_const (by fun_prop)
  rcases hx with hx | hx
  · exact Or.inl (lt_of_lt_of_le hx (le_max_left ..)).ne'
  · exact Or.inr (div_pos_of_neg_of_neg (by norm_num) hx).le

private lemma tail_strict {ξ x y : ℝ} (hx : 0 < 1 + ξ * x) (hy : 0 < 1 + ξ * y)
    (hxy : x < y) : tail ξ y < tail ξ x := by
  simp only [tail, max_eq_left hx.le, max_eq_left hy.le]
  rcases lt_trichotomy ξ 0 with h | h | h
  · simp only [ite_eq_right h.ne]
    exact rpow_lt_rpow hy.le (by nlinarith) (div_pos_of_neg_of_neg (by norm_num) h)
  · simp only [ite_eq_left h]
    exact exp_lt_exp.mpr (neg_lt_neg hxy)
  · simp only [ite_eq_right h.ne']
    exact rpow_lt_rpow_of_neg hx (by gcongr) (div_neg_of_neg_of_pos (by norm_num) h)

private lemma tail_pareto (ξ β : ℝ) (hβ : 0 < β) (x : ℝ) (hx : 0 ≤ x) :
    (generalizedParetoDistributionFunction ξ β hβ).val (β * x) = 1 - tail ξ x := by
  have hy := mul_nonneg hβ.le hx
  obtain ⟨_, _, _, hz, hi, he⟩ := (generalizedParetoDistributionFunction ξ β hβ).property
  by_cases h : ξ = 0
  · rw [hz _ hy h, tail, ite_eq_left h, neg_div, mul_div_cancel_left₀ _ hβ.ne']
  have hq : ξ * (β * x) / β = ξ * x := by field_simp
  by_cases hb : 0 < 1 + ξ * x
  · rw [hi _ hy h (by rwa [hq]), hq, tail, ite_eq_right h, max_eq_left hb.le]
    rfl
  have hn : ξ < 0 := lt_of_not_ge fun hc => hb (by have := mul_nonneg hc hx; linarith)
  have hy' : -β / ξ ≤ β * x := by
    rw [div_le_iff_of_neg hn, mul_assoc, mul_comm x]
    nlinarith [mul_le_mul_of_nonneg_left (show ξ * x ≤ -1 by linarith) hβ.le]
  rw [he _ hn hy', tail, ite_eq_right h, max_eq_right (not_lt.mp hb),
    zero_rpow (div_ne_zero (by norm_num) h), sub_zero]

private lemma gev_value {H : StieltjesFunction ℝ} {μ σ ξ : ℝ} (hg : IsGEV H μ σ ξ)
    (t : ℝ) (ht : 0 < 1 + ξ * ((t - μ) / σ) ∨ ξ < 0) :
    H t = exp (-tail ξ ((t - μ) / σ)) := by
  obtain ⟨hi, hz, _, he⟩ := hg t
  by_cases h : ξ = 0
  · rw [hz h, gumbelCDF, tail, ite_eq_left h, neg_div]
  rw [tail, ite_eq_right h]
  rcases lt_or_ge 0 (1 + ξ * ((t - μ) / σ)) with hb | hb
  · rw [max_eq_left hb.le, hi h hb]
  · have hn := ht.resolve_left hb.not_gt
    rw [he hn ((div_le_iff_of_neg hn).mpr (by linarith)), max_eq_right hb,
      zero_rpow (div_ne_zero (by norm_num) h), neg_zero, exp_zero]

variable {F : StieltjesFunction ℝ} {ξ : ℝ}

private lemma normalizers (hF : IsDistributionFunction F) (H : StieltjesFunction ℝ)
    (hH : IsDistributionFunction H) (hn : ∀ c : ℝ, H ≠ cdf (Measure.dirac c))
    (μ σ : ℝ) (hσ : 0 < σ) (hg : IsGEV H μ σ ξ)
    (hd : F ∈ (maximumDomainOfAttraction H hH hn).val) :
    ∃ a b : ℕ+ → ℝ, (∀ n, 0 < a n) ∧ ∀ x : ℝ, 0 < 1 + ξ * x ∨ ξ < 0 →
      Tendsto (fun n : ℕ+ => (n : ℝ) * (1 - F (b n + a n * x))) atTop (𝓝 (tail ξ x)) := by
  obtain ⟨a, b, ha, ht⟩ :=
    (mem_maximumDomainOfAttraction_iff_exceedances H hH hn F hF).mp hd
  refine ⟨fun n => a n * σ, fun n => b n + a n * μ, fun n => mul_pos (ha n) hσ, ?_⟩
  intro x hx
  let t := μ + σ * x
  let z := fun y : ℝ => (y - μ) / σ
  have hz : z t = x := by dsimp [z, t]; field_simp; ring
  have hzt : 0 < 1 + ξ * z t ∨ ξ < 0 := hz.symm ▸ hx
  have hc : ContinuousAt z t := by unfold z; fun_prop
  have he : ∀ᶠ y in 𝓝 t, 0 < 1 + ξ * z y ∨ ξ < 0 := by
    rcases hzt with h | h
    · have hi : ContinuousAt (fun y => 1 + ξ * z y) t :=
        continuousAt_const.add (continuousAt_const.mul hc)
      exact (continuousAt_const.eventually_lt hi h).mono fun _ h' => Or.inl h'
    exact Eventually.of_forall fun _ => Or.inr h
  have hcont : ContinuousAt (↑H) t := by
    apply ContinuousAt.congr (Real.continuous_exp.continuousAt.comp ((tail_cont hzt).comp hc).neg)
    filter_upwards [he] with y hy using (gev_value hg y hy).symm
  have ht' := ht t hcont
  have hv : H t = exp (-tail ξ x) := (gev_value hg t hzt).trans (by rw [← hz])
  simp only [hv, ite_eq_right (exp_pos _).ne', log_exp, neg_neg] at ht'
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [t]
  rw [mul_add, ← add_assoc, ← mul_assoc]

private lemma crossing_index (hF : IsDistributionFunction F) (b : ℕ+ → ℝ)
    (hb : Tendsto (fun n : ℕ+ => (n : ℝ) * (1 - F (b n))) atTop (𝓝 1)) :
    ∃ N : {u : ℝ // F u < 1} → ℕ+, Tendsto N atTop atTop ∧
      Tendsto (fun u => (N u : ℝ) * (1 - F u.val)) atTop (𝓝 1) := by
  let U := {u : ℝ // F u < 1}
  let p := fun u : U => 1 - F u.val
  have hp (u : U) : 0 < p u := sub_pos.mpr u.property
  have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hb' : Tendsto (fun n => 1 - F (b n)) atTop (𝓝 0) := by
    refine (hb.div_atTop hn).congr' (Eventually.of_forall fun n => ?_)
    exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr n.pos : 0 < (n : ℝ)).ne'
  -- The center values approach the endpoint from below. No inverse of F is needed.
  have ht : Tendsto p atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun u => hx.trans (hp u), ?_⟩
    intro x hx
    obtain ⟨n, h₁, h₂⟩ := ((hb.eventually (eventually_gt_nhds zero_lt_one)).and
      (hb'.eventually (eventually_lt_nhds hx))).exists
    have h : F (b n) < 1 := sub_pos.mp (pos_of_mul_pos_right h₁ (by positivity))
    filter_upwards [eventually_ge_atTop (⟨b n, h⟩ : U)] with u hu
    exact lt_of_le_of_lt (sub_le_sub_left (F.mono hu) 1) h₂
  let N := fun u : U => (⟨⌊(p u)⁻¹⌋₊, Nat.floor_pos.mpr ((one_le_inv₀ (hp u)).mpr
    (sub_le_self _ (hF.mem_Icc u.val).1))⟩ : ℕ+)
  refine ⟨N, ?_, ?_⟩
  · have h : Tendsto p atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hp⟩
    have h' := tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)
    exact tendsto_atTop.mpr fun n => h'.eventually (eventually_ge_atTop (n : ℕ))
  have hlo : Tendsto (fun u => 1 - p u) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards with u
    have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (p u)⁻¹) (hp u)
    rw [inv_mul_cancel₀ (hp u).ne'] at h
    change 1 - p u ≤ (⌊(p u)⁻¹⌋₊ : ℝ) * p u
    linarith
  · filter_upwards with u
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr (hp u).le))
      (hp u).le).trans_eq (inv_mul_cancel₀ (hp u).ne')

private lemma centered {ι : Type*} {l : Filter ι} (p : ι → ℝ → ℝ) (d : ι → ℝ)
    (hm : ∀ i, Antitone (p i)) (hd : Tendsto (fun i => p i (d i)) l (𝓝 1))
    (ht : ∀ x, 0 < 1 + ξ * x → Tendsto (fun i => p i x) l (𝓝 (tail ξ x))) :
    Tendsto d l (𝓝 0) := by
  have hs : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + ξ * x := by
    have hh : ContinuousAt (fun t : ℝ => 1 + ξ * t) 0 := by fun_prop
    exact continuousAt_const.eventually_lt hh (by simp)
  have hz : tail ξ 0 = 1 := by simp [tail]
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hys, hxy⟩ := ((frequently_lt_nhds (0 : ℝ)).and_eventually
      (hs.and (lt_mem_nhds hx))).exists
    have h := tail_strict hys (by simp) hy
    rw [hz] at h
    filter_upwards [hd.eventually_lt (ht y hys) h] with i hi
    exact lt_trans hxy (lt_of_not_ge fun hle => hi.not_ge (hm i hle))
  · intro x hx
    obtain ⟨y, hy, hys, hyx⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
      (hs.and (gt_mem_nhds hx))).exists
    have h := tail_strict (by simp) hys hy
    rw [hz] at h
    filter_upwards [(ht y hys).eventually_lt hd h] with i hi
    exact lt_trans (lt_of_not_ge fun hle => hi.not_ge (hm i hle)) hyx

private lemma moving_tail {ι : Type*} {l : Filter ι} (p : ι → ℝ → ℝ)
    (hm : ∀ i, Antitone (p i)) (x : ℝ) (hx : 0 ≤ x)
    (ht : ∀ z, 0 < 1 + ξ * z ∨ ξ < 0 → Tendsto (fun i => p i z) l (𝓝 (tail ξ z)))
    {z : ι → ℝ} (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => p i (z i)) l (𝓝 (tail ξ x)) := by
  have hc : ContinuousAt (tail ξ) x := tail_cont (by
    by_cases h : ξ < 0
    · exact Or.inr h
    exact Or.inl (by have := mul_nonneg (not_lt.mp h) hx; linarith))
  have hs : ∀ᶠ y in 𝓝 x, 0 < 1 + ξ * y ∨ ξ < 0 := by
    by_cases h : ξ < 0
    · exact Eventually.of_forall fun _ => Or.inr h
    have he : ContinuousAt (fun t : ℝ => 1 + ξ * t) x := by fun_prop
    have hpos : 0 < 1 + ξ * x := by have := mul_nonneg (not_lt.mp h) hx; linarith
    exact (continuousAt_const.eventually_lt he hpos).mono fun _ h' => Or.inl h'
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨y, hy, hys, hay⟩ := ((frequently_gt_nhds x).and_eventually
      (hs.and (hc.tendsto.eventually (lt_mem_nhds ha)))).exists
    filter_upwards [hz.eventually (gt_mem_nhds hy), (ht y hys).eventually (lt_mem_nhds hay)]
      with i hi hii using lt_of_lt_of_le hii (hm i (le_of_lt hi))
  · intro a ha
    obtain ⟨y, hy, hys, hya⟩ := ((frequently_lt_nhds x).and_eventually
      (hs.and (hc.tendsto.eventually (gt_mem_nhds ha)))).exists
    filter_upwards [hz.eventually (lt_mem_nhds hy), (ht y hys).eventually (gt_mem_nhds hya)]
      with i hi hii using lt_of_le_of_lt (hm i (le_of_lt hi)) hii

private lemma uniform_tail {ι : Type*} {l : Filter ι} (p : ι → ℝ → ℝ) (d : ι → ℝ)
    (hm : ∀ i, Antitone (p i)) (hp : ∀ i x, 0 ≤ p i x)
    (ht : ∀ x, 0 < 1 + ξ * x ∨ ξ < 0 → Tendsto (fun i => p i x) l (𝓝 (tail ξ x)))
    (hd : Tendsto d l (𝓝 0)) (hc : Tendsto (fun i => p i (d i)) l (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℝ, 0 ≤ x →
      |p i (d i + x) / p i (d i) - tail ξ x| < ε := by
  let q := fun i x => p i (d i + x) / p i (d i)
  -- Let both the threshold and the normalized excess move in the product filter.
  have compact (R : ℝ) : TendstoUniformlyOn q (tail ξ) l (Icc 0 R) := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x hx
    let f := l ×ˢ 𝓝[Icc 0 R] x
    have hi : Tendsto Prod.fst f l := tendsto_fst
    have hy : Tendsto Prod.snd f (𝓝 x) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hz : Tendsto (fun a => d a.1 + a.2) f (𝓝 x) := by
      simpa only [Function.comp_def, zero_add] using (hd.comp hi).add hy
    have hnum := moving_tail (fun a : ι × ℝ => p a.1) (fun a => hm a.1) x hx.1
      (ξ := ξ) (fun z hz => (ht z hz).comp hi) hz
    have hq : Tendsto (fun a => q a.1 a.2) f (𝓝 (tail ξ x)) := by
      have hv := hnum.div (hc.comp hi) one_ne_zero
      rw [div_one] at hv
      exact hv
    have hcont : ContinuousAt (tail ξ) x := tail_cont (by
      rcases lt_or_ge ξ 0 with h | h
      · exact Or.inr h
      exact Or.inl (by have := mul_nonneg h hx.1; linarith))
    exact ((hcont.tendsto.comp hy).prodMk_nhds hq).mono_right (nhds_le_uniformity _)
  let G := generalizedParetoDistributionFunction ξ 1 one_pos
  have eq (x : ℝ) (hx : 0 ≤ x) : tail ξ x = 1 - G.val x := by
    have he := tail_pareto ξ 1 one_pos x hx
    rw [one_mul] at he
    change tail ξ x = 1 - (generalizedParetoDistributionFunction ξ 1 one_pos).val x
    rw [he, sub_sub_cancel]
  intro ε hε
  have he := half_pos hε
  obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (G.property.1.2.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith)))).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (compact R) _ he] with i hi x hx
  change |q i x - tail ξ x| < ε
  rcases le_total x R with hxR | hRx
  · rw [← Real.dist_eq, dist_comm]
    exact (hi x ⟨hx, hxR⟩).trans (half_lt_self hε)
  -- Beyond R, both survival functions are small by monotonicity.
  have hbound := hi R ⟨hR, le_rfl⟩
  rw [Real.dist_eq, eq R hR, abs_lt] at hbound
  have hle : q i x ≤ q i R := div_le_div_of_nonneg_right
    (hm i (add_le_add_right hRx _)) (hp _ _)
  have hge : 0 ≤ q i x := div_nonneg (hp _ _) (hp _ _)
  have htop := (G.property.2.1 x).2
  have hmon := G.val.mono hRx
  change 1 - ε / 2 < G.val R at hsmall
  rw [eq x hx, abs_lt]
  constructor <;> linarith

private lemma approximation (hF : IsDistributionFunction F) (H : StieltjesFunction ℝ)
    (hH : IsDistributionFunction H) (hn : ∀ c : ℝ, H ≠ cdf (Measure.dirac c))
    (μ σ : ℝ) (hσ : 0 < σ) (hg : IsGEV H μ σ ξ)
    (hd : F ∈ (maximumDomainOfAttraction H hH hn).val) :
    ∃ β : {u : ℝ // F u < 1} → ℝ, ∃ hp : ∀ u, 0 < β u,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in (atTop : Filter {u : ℝ // F u < 1}), ∀ y : ℝ, 0 ≤ y →
        |(F (u.val + y) - F u.val) / (1 - F u.val) -
          (generalizedParetoDistributionFunction ξ (β u) (hp u)).val y| < ε := by
  obtain ⟨a, b, ha, ht⟩ := normalizers hF H hH hn μ σ hσ hg hd
  have hb := ht 0 (Or.inl (by simp))
  simp only [mul_zero, add_zero, show tail ξ 0 = 1 by simp [tail]] at hb
  obtain ⟨N, hN, hc⟩ := crossing_index hF b hb
  let U := {u : ℝ // F u < 1}
  let p := fun (u : U) (x : ℝ) => (N u : ℝ) * (1 - F (b (N u) + a (N u) * x))
  let d := fun u : U => (u.val - b (N u)) / a (N u)
  have pos (u : U) : 0 < (N u : ℝ) := Nat.cast_pos.mpr (N u).pos
  have mono (u : U) : Antitone (p u) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (F.mono
      (add_le_add_right (mul_le_mul_of_nonneg_left hxy (ha _).le) _)) _) (pos u).le
  have nn (u : U) (x : ℝ) : 0 ≤ p u x :=
    mul_nonneg (pos u).le (sub_nonneg.mpr (hF.mem_Icc _).2)
  have eval (u : U) : b (N u) + a (N u) * d u = u.val := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ (ha _).ne', add_sub_cancel]
  have scale : Tendsto (fun u => p u (d u)) atTop (𝓝 1) := by
    simpa only [p, eval] using hc
  have lim (x : ℝ) (hx : 0 < 1 + ξ * x ∨ ξ < 0) :
      Tendsto (fun u => p u x) atTop (𝓝 (tail ξ x)) := (ht x hx).comp hN
  have shift := centered p d mono scale (ξ := ξ) (fun x hx => lim x (Or.inl hx))
  refine ⟨fun u => a (N u), fun _ => ha _, fun ε hε => ?_⟩
  filter_upwards [uniform_tail p d mono nn lim shift scale ε hε] with u hu y hy
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ y = a (N u) * x :=
    ⟨y / a (N u), div_nonneg hy (ha _).le, (mul_div_cancel₀ _ (ha _).ne').symm⟩
  have hi := hu x hx
  simp only [p, mul_add, ← add_assoc, eval, mul_div_mul_left _ _ (pos u).ne'] at hi
  rw [tail_pareto ξ _ (ha _) x hx]
  have hh : 0 < 1 - F u.val := sub_pos.mpr u.property
  rw [show (F (u.val + a (N u) * x) - F u.val) / (1 - F u.val) =
      1 - (1 - F (u.val + a (N u) * x)) / (1 - F u.val) by field_simp; ring,
    sub_sub_sub_cancel_left, abs_sub_comm]
  exact hi

private lemma records :
    (extractBlockMaximaAndStrictThresholdExcesses 3 2 (by decide) 6 ![2,8,9,1,4,5]).val =
      ([9,5],[2,3]) ∧
    (extractBlockMaximaAndStrictThresholdExcesses 3 3 (by decide) 6 ![2,8,9,1,4,5,3,2,4]).val =
      ([9,5,4],[2,3]) ∧ (2 : ℝ) / 6 ≠ 2 / 9 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  norm_num [extractBlockMaximaAndStrictThresholdExcesses, List.ofFn_succ, hu,
    Finset.sup'_insert, Finset.sup'_singleton, finProdFinEquiv, Fin.succ, Fin.ext_iff,
    List.filterMap_cons, max_def]

private lemma exponential :
    (∀ u y : ℝ, 0 ≤ u → 0 ≤ y →
      (cond (expMeasure 1) (Ioi u) {x : ℝ | x - u ≤ y}).toReal = 1 - exp (-y)) ∧
    (cdf (expMeasure 1) (log 2)) ^ 2 = 1 / 4 ∧ (1 : ℝ) / 4 < exp (-1) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have c (x : ℝ) (hx : 0 ≤ x) : cdf (expMeasure 1) x = 1 - exp (-x) := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hx, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro u y hu hy
    have hF : IsDistributionFunction (cdf (expMeasure 1)) :=
      ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
    have hu1 : cdf (expMeasure 1) u < 1 := by rw [c _ hu]; exact sub_lt_self _ (exp_pos _)
    have he := thresholdExcessCdf _ hF u hu1 y
    rw [measure_cdf, ite_eq_right hy.not_gt, c _ (add_nonneg hu hy), c _ hu,
      neg_add, exp_add, sub_sub_cancel] at he
    refine he.trans ((div_eq_iff (exp_pos _).ne').mpr ?_)
    ring
  · rw [c _ (log_nonneg (by norm_num)), exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) (lt_trans exp_one_lt_d9 (by norm_num))

private lemma returns (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℝ) (hT : 1 < T)
    (hc : Continuous (cdf μ)) :
    let q := cdfQuantile μ (1 - 1 / T)
    1 - cdf μ q = 1 / T ∧
    (StrictMonoOn (cdf μ) {t | cdf μ t ∈ Ioo (0 : ℝ) 1} →
      ∀ z, 1 - cdf μ z = 1 / T → z = q) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (k : ℕ) (X : Fin k → Ω → ℝ),
      iIndepFun X P → (∀ i, HasLaw (X i) μ P) →
      P.real {ω | ∃ i, q < X i ω} = 1 - (1 - 1 / T) ^ k := by
  let q := cdfQuantile μ (1 - 1 / T)
  have hT₀ := zero_lt_one.trans hT
  have hp : 1 - 1 / T ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hT₀).mpr hT), sub_lt_self _ (one_div_pos.mpr hT₀)⟩
  have hq : cdf μ q = 1 - 1 / T := cdf_cdfQuantile_eq_of_continuous μ hc hp
  have he : 1 - cdf μ q = 1 / T := by rw [hq, sub_sub_cancel]
  refine ⟨he, ?_, ?_⟩
  · intro hs z hz
    have h : cdf μ z = 1 - 1 / T := by linarith
    exact hs.injOn (x₁ := z) (x₂ := q) (h.symm ▸ hp : cdf μ z ∈ Ioo 0 1)
      (hq.symm ▸ hp : cdf μ q ∈ Ioo 0 1) (h.trans hq.symm)
  intro Ω _ P k X hi hl
  cases k with
  | zero => simp
  | succ k =>
    have hpos : 0 < 1 - cdf μ q := he.symm ▸ one_div_pos.mpr hT₀
    have hF : IsDistributionFunction (cdf μ) := ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
    have hz := thresholdExcessCdf _ hF q (sub_pos.mp hpos) 0
    rw [measure_cdf] at hz
    simp only [lt_self_iff_false, ite_false, add_zero, sub_self, zero_div] at hz
    have hm := measureReal_maximum_gt_eq_of_threshold_excess (n := ⟨k + 1, by omega⟩)
      hi hl hpos (le_refl (0 : ℝ))
    rw [add_zero, measureReal_def (cond μ _), hz, sub_zero, mul_one, he] at hm
    have hevent : {ω | ∃ i, q < X i ω} = {ω | q < ⨆ i, X i ω} := by
      ext ω
      exact (lt_ciSup_iff (finite_range (fun i => X i ω)).bddAbove).symm
    exact (congrArg P.real hevent).trans hm

/-- For a real distribution function `F` and `u` with `F u < 1`, the strict excess CDF
`E u y` is zero for `y < 0`. For `y ≥ 0`, `1 - F (u + y) = (1 - F u) * (1 - E u y)`.
For blocks of size three at threshold six, `[2, 8, 9, 1, 4, 5]` and its extension by `[3, 2, 4]`
have the same excesses `[2, 3]`, and `2/6 ≠ 2/9`. For rate-one exponentials,
all nonnegative thresholds give the excess CDF `1 - exp (-y)` for `y ≥ 0`. At `log 2`,
the squared rate-one exponential CDF is `1/4`, below `exp (-1)`.

For a continuous block CDF, the quantile at `1 - 1 / T` for `T > 1` has exceedance probability
`1 / T`, uniquely if the CDF increases strictly at interior probabilities. Independent blocks
of that law have probability `1 - (1 - 1/T)^k` of at least one exceedance in `k` blocks,
about 0.6513 for ten blocks at period ten. If `F` belongs to the maximum domain of a
nondegenerate GEV with positive scale, some positive threshold-dependent scale gives a
same-shape generalized Pareto approximation, uniformly on nonnegative excesses as thresholds
increase through `F u < 1`, also when the right endpoint is finite. -/
public def excessAndReturn (F : StieltjesFunction ℝ) (hF : IsDistributionFunction F) :
    { E : {u : ℝ // F u < 1} → ℝ → ℝ //
      (∀ u y, E u y = (cond F.measure (Ioi u.val) {x : ℝ | x - u.val ≤ y}).toReal ∧
        E u y = if y < 0 then 0 else (F (u.val + y) - F u.val) / (1 - F u.val)) ∧
      (∀ u y, 0 ≤ y → 1 - F (u.val + y) = (1 - F u.val) * (1 - E u y)) ∧
      ((extractBlockMaximaAndStrictThresholdExcesses 3 2 (by decide) 6 ![2,8,9,1,4,5]).val =
        ([9,5],[2,3]) ∧
       (extractBlockMaximaAndStrictThresholdExcesses 3 3 (by decide) 6 ![2,8,9,1,4,5,3,2,4]).val =
        ([9,5,4],[2,3]) ∧ (2 : ℝ) / 6 ≠ 2 / 9) ∧
      ((∀ u y : ℝ, 0 ≤ u → 0 ≤ y →
        (cond (expMeasure 1) (Ioi u) {x : ℝ | x - u ≤ y}).toReal = 1 - exp (-y)) ∧
        (cdf (expMeasure 1) (log 2)) ^ 2 = 1 / 4 ∧ (1 : ℝ) / 4 < exp (-1)) ∧
      ((0.65125 : ℝ) < 1 - (1 - 1 / 10) ^ 10 ∧ (1 : ℝ) - (1 - 1 / 10) ^ 10 < 0.65135) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℝ), 1 < T → Continuous (cdf μ) →
        let q := cdfQuantile μ (1 - 1 / T)
        1 - cdf μ q = 1 / T ∧
        (StrictMonoOn (cdf μ) {t | cdf μ t ∈ Ioo (0 : ℝ) 1} →
          ∀ z, 1 - cdf μ z = 1 / T → z = q) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (k : ℕ) (X : Fin k → Ω → ℝ),
          iIndepFun X P → (∀ i, HasLaw (X i) μ P) →
          P.real {ω | ∃ i, q < X i ω} = 1 - (1 - 1 / T) ^ k) ∧
      ∀ (H : StieltjesFunction ℝ) (hH : IsDistributionFunction H)
        (hn : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) (μ σ ξ : ℝ),
        0 < σ → IsGEV H μ σ ξ → F ∈ (maximumDomainOfAttraction H hH hn).val →
        ∃ β : {u : ℝ // F u < 1} → ℝ, ∃ hp : ∀ u, 0 < β u,
          ∀ ε : ℝ, 0 < ε → ∀ᶠ u in (atTop : Filter {u : ℝ // F u < 1}), ∀ y : ℝ, 0 ≤ y →
            |E u y - (generalizedParetoDistributionFunction ξ (β u) (hp u)).val y| < ε } := by
  refine ⟨fun u y => if y < 0 then 0 else (F (u.val + y) - F u.val) / (1 - F u.val),
    fun u y => ⟨(thresholdExcessCdf F hF u.val u.property y).symm, rfl⟩,
    ?_, records, exponential, by norm_num, fun μ _ => returns μ, ?_⟩
  · intro u y hy
    have hp := sub_pos.mpr u.property
    simp only [ite_eq_right hy.not_gt]
    field_simp
    ring
  intro H hH hn μ σ ξ hσ hg hd
  obtain ⟨β, hp, h⟩ := approximation hF H hH hn μ σ hσ hg hd
  refine ⟨β, hp, fun ε hε => ?_⟩
  filter_upwards [h ε hε] with u hu y hy
  simpa only [ite_eq_right hy.not_gt] using hu y hy

end

end MathlibExt.Probability.ThresholdExcess
