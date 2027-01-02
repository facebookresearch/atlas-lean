/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Noise
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import MathlibExt.Probability.BrownianTimeInversion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Persistence of the surviving prefix

Use reflection and the Gaussian moment generating function to estimate the
exponential moment of the largest Brownian excursion. This turns the pathwise
drift into a geometric moment bound on log levels, uniform over the final
fraction of a time step.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open Set Filter Topology ProbabilityTheory MeasureTheory Real
open scoped NNReal ENNReal

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j : ℕ} {V : State p → ℝ} {K η : ℝ}

/-- Maximum absolute value of the driver coordinates up to time `t`. -/
def excursion (p : FoodChainParams) (t : ℝ≥0) (w : p.Paths) : ℝ :=
  ‖(⟨fun s => fun i => w i s, by fun_prop⟩ : C(Icc (0 : ℝ≥0) t, State p))‖

/-- For fixed `t`, the maximum excursion is continuous in the paths. -/
theorem excursion_continuous (p : FoodChainParams) (t : ℝ≥0) : Continuous (p.excursion t) := by
  unfold excursion
  apply Continuous.norm
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  simp only [Function.uncurry, ContinuousMap.coe_mk]
  fun_prop

/-- By `ContinuousMap.norm_coe_le_norm`, the excursion bounds the norm of the driving
vector at any time up to `t`. -/
theorem norm_le_excursion (p : FoodChainParams) {t s : ℝ≥0} (w : p.Paths) (hs : s ≤ t) :
    ‖fun i => w i s‖ ≤ p.excursion t w := by
  let v : C(Icc (0 : ℝ≥0) t, State p) := ⟨fun s => fun i => w i s, by fun_prop⟩
  exact v.norm_coe_le_norm ⟨s, bot_le, hs⟩

/-- Twice a bound on the operator norm of the linear noise transformation. -/
def amplitude (p : FoodChainParams) : ℝ :=
  2 * (1 + ‖p.Gamma.transpose.mulVecLin.toContinuousLinearMap‖)

/-- The input oscillation is at most the amplitude times the excursion over the same horizon. -/
theorem input_oscillation (p : FoodChainParams) (t : ℝ≥0) (z : State p) (w : p.Paths) :
    Oscillation (p.input z w) t (p.amplitude * p.excursion t w) := by
  intro s hs r hr i
  let A := p.Gamma.transpose.mulVecLin.toContinuousLinearMap
  let x (t : ℝ) : State p := fun j => w j t.toNNReal
  have hx (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) := p.norm_le_excursion (s := s.toNNReal) w
    (by simpa using Real.toNNReal_le_toNNReal hs.2)
  have he : p.input z w s i - p.input z w r i = A (x s - x r) i := by
    change z i + A (x s - fun j => w j 0) i - (z i + A (x r - fun j => w j 0) i) = _
    simp only [map_sub, Pi.sub_apply]
    ring
  rw [he]
  apply (le_abs_self _).trans
  apply (norm_le_pi_norm (A (x s - x r)) i).trans
  apply (A.le_opNorm _).trans
  have hsr : ‖x s - x r‖ ≤ p.excursion t w + p.excursion t w :=
    (norm_sub_le _ _).trans (add_le_add (hx _ hs) (hx _ hr))
  change _ ≤ 2 * (1 + ‖A‖) * p.excursion t w
  linarith [mul_le_mul_of_nonneg_left hsr (norm_nonneg A),
    show 0 ≤ p.excursion t w from norm_nonneg _]

namespace Driver

variable (D : p.Driver P) [IsProbabilityMeasure P]

private lemma sup_meas {B : ℝ≥0 → Ω → ℝ} (hm : ∀ s, Measurable (B s))
    (hc : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) :
    Measurable (fun ω => ⨆ s : Icc (0 : ℝ≥0) t, B s ω) := by
  let f (ω) : C(ℝ≥0, ℝ) := ⟨fun s => B s ω, hc ω⟩
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.mpr hm
  have hs : LowerSemicontinuous (fun w : C(ℝ≥0, ℝ) => ⨆ s : Icc (0 : ℝ≥0) t, w s) := by
    apply lowerSemicontinuous_ciSup
    · intro w
      exact (isCompact_range (w.continuous.comp
        (continuous_subtype_val (p := (· ∈ Icc (0 : ℝ≥0) t))))).bddAbove
    · exact fun s => (continuous_eval_const (s : ℝ≥0)).lowerSemicontinuous
  exact hs.measurable.comp hf

private lemma max_moment {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous fun s => B s ω)
    {t : ℝ≥0} (ht : 0 < t) (r : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (exp (r * ⨆ s : Icc (0 : ℝ≥0) t, B s ω)) ∂P) ≤
      ENNReal.ofReal (2 * exp (t * r ^ 2 / 2)) := by
  have hlaw := MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
    hB hm hc ht
  let f (x : ℝ) := ENNReal.ofReal (exp (r * x))
  have hf : Measurable f := by unfold f; fun_prop
  have hmgf (a : ℝ) : (∫⁻ ω, ENNReal.ofReal (exp (a * B t ω)) ∂P) =
      ENNReal.ofReal (exp ((t : ℝ) * a ^ 2 / 2)) := by
    have hi : Integrable (fun ω => exp (a * B t ω)) P := by
      rw [← mgf_pos_iff, mgf_gaussianReal (hB.hasLaw_eval t)]
      exact exp_pos _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le)]
    change ENNReal.ofReal (mgf (B t) P a) = _
    rw [mgf_gaussianReal (hB.hasLaw_eval t), zero_mul, zero_add]
  have hme : Measurable (fun ω => |B t ω|) := continuous_abs.measurable.comp (hm t)
  rw [← lintegral_map hf (sup_meas hm hc t), hlaw, lintegral_map hf hme]
  have hmeas : Measurable (fun ω => ENNReal.ofReal (exp (r * B t ω))) := by fun_prop
  apply le_trans (b := ∫⁻ ω, ENNReal.ofReal (exp (r * B t ω)) +
      ENNReal.ofReal (exp (-r * B t ω)) ∂P)
  · apply lintegral_mono
    intro ω
    dsimp only [f]
    rcases le_total 0 (B t ω) with h | h
    · rw [abs_of_nonneg h]; exact le_self_add
    rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_self
  rw [lintegral_add_left hmeas, hmgf, hmgf, neg_sq, two_mul,
    ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]

/-- At positive time `t`, the exponential moment of the excursion at every nonnegative
argument `r` is at most `4 n exp(t r² / 2)` for a probability driver. -/
theorem excursion_moment {t : ℝ≥0} (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ ω, ENNReal.ofReal (exp (r * p.excursion t (D.paths ω))) ∂P) ≤
      ENNReal.ofReal (4 * p.n * exp (t * r ^ 2 / 2)) := by
  let I := Icc (0 : ℝ≥0) t
  let X (i : Fin p.n) (s : ℝ≥0) (ω : Ω) := D.paths ω i s
  have hm (i) (s) : Measurable (X i s) :=
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply i).comp D.measurable)
  have hc (i) (ω) : Continuous (fun s => X i s ω) := (D.paths ω i).continuous
  let Z (B : ℝ≥0 → Ω → ℝ) (ω : Ω) := ENNReal.ofReal (exp (r * ⨆ s : I, B s ω))
  have hz (B : ℝ≥0 → Ω → ℝ) (hm' : ∀ s, Measurable (B s))
      (hc' : ∀ ω, Continuous fun s => B s ω) : Measurable (Z B) :=
    (measurable_const.mul (sup_meas hm' hc' t)).exp.ennreal_ofReal
  have hmz (i) := hz (X i) (hm i) (hc i)
  have hmz' (i) := hz (-X i) (fun s => (hm i s).neg) (fun ω => (hc i ω).neg)
  have hpt (B : ℝ≥0 → Ω → ℝ) (hc' : ∀ ω, Continuous fun s => B s ω)
      (ω : Ω) (s : I) : ENNReal.ofReal (exp (r * B s ω)) ≤ Z B ω := by
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hr
    exact le_ciSup (isCompact_range ((hc' ω).comp (continuous_subtype_val
      (p := (· ∈ I))))).bddAbove s
  let G (i : Fin p.n) (ω : Ω) := Z (X i) ω + Z (-X i) ω
  have hg (ω) : ENNReal.ofReal (exp (r * p.excursion t (D.paths ω))) ≤ ∑ i, G i ω := by
    have : Nonempty (Fin p.n) := ⟨⟨0, by have := p.hn; omega⟩⟩
    have : Nonempty I := ⟨⟨0, bot_le, bot_le⟩⟩
    let f (x : I × Fin p.n) := |D.paths ω x.2 x.1|
    have hf : Continuous f := by unfold f; fun_prop
    obtain ⟨⟨s, i⟩, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
    have hle : p.excursion t (D.paths ω) ≤ |X i s ω| := by
      unfold excursion
      apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
      intro a
      apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro l
      exact hmax (mem_univ (a, l))
    apply (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hr))).trans
    apply le_trans _ (Finset.single_le_sum (f := fun i => G i ω)
      (fun _ _ => bot_le) (Finset.mem_univ i))
    rcases le_total 0 (X i s ω) with h | h
    · rw [abs_of_nonneg h]
      exact (hpt _ (hc i) ω s).trans le_self_add
    rw [abs_of_nonpos h]
    exact (hpt (-X i) (fun ω => (hc i ω).neg) ω s).trans le_add_self
  apply (lintegral_mono hg).trans
  rw [lintegral_finsetSum _ (show ∀ i ∈ Finset.univ, Measurable (G i) from
    fun i _ => (hmz i).add (hmz' i))]
  let b := 2 * exp ((t : ℝ) * r ^ 2 / 2)
  apply le_trans (b := ∑ _ : Fin p.n, (ENNReal.ofReal b + ENNReal.ofReal b))
  · apply Finset.sum_le_sum
    intro i _
    unfold G
    rw [lintegral_add_left (hmz i)]
    exact add_le_add (max_moment (D.brownian i) (hm i) (hc i) ht r)
      (max_moment (D.brownian i).neg (fun s => (hm i s).neg) (fun ω => (hc i ω).neg) ht r)
  have hb : 0 ≤ b := by unfold b; positivity
  rw [← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg hb hb)]
  apply ENNReal.ofReal_le_ofReal
  simp [b]
  linarith

omit [IsProbabilityMeasure P] in
/-- Almost surely the maximum excursion divided by time tends to zero. -/
theorem excursion_sublinear : ∀ᵐ ω ∂P,
    Tendsto (fun t : ℝ≥0 => p.excursion t (D.paths ω) / t) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun t : ℝ≥0 => D.paths ω i t / t) atTop (𝓝 0) :=
    ae_all_iff.mpr fun i => (D.brownian i).ae_div_time_tendsto_zero
  filter_upwards [hall] with ω hω
  have htop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun t => ha.trans_le (div_nonneg (norm_nonneg _) t.coe_nonneg)
  intro a ha
  have hε := half_pos ha
  have he : ∀ᶠ t : ℝ≥0 in atTop, ∀ i, |D.paths ω i t / t| < a / 2 :=
    eventually_all.mpr fun i => (hω i).abs.eventually_lt_const (by simpa using hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp he
  have hsmall := (tendsto_const_nhds (x := p.excursion T (D.paths ω))).div_atTop htop
  filter_upwards [hsmall.eventually_lt_const hε, htop.eventually (eventually_gt_atTop 0)]
    with t ht ht0
  apply lt_of_le_of_lt _ (half_lt_self ha)
  rw [div_le_iff₀ ht0]
  unfold excursion
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  rcases le_or_gt s.val T with hs | hs
  · exact (p.norm_le_excursion (D.paths ω) hs).trans ((div_lt_iff₀ ht0).mp ht).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hsi := hT s hs.le i
  rw [abs_div, abs_of_nonneg s.val.coe_nonneg, div_lt_iff₀
    (show 0 < (s.val : ℝ) from lt_of_le_of_lt T.coe_nonneg hs)] at hsi
  exact hsi.le.trans (mul_le_mul_of_nonneg_left s.property.2 hε.le)

omit [IsProbabilityMeasure P] in
/-- The average densities and log slopes of the continuous-input flow converge almost
surely to those of the invasion cut `j ≤ n` from each fixed log vector. -/
theorem rates (hj : j ≤ p.n) (hcut : p.InvasionCut j) (z : State p) :
    ∀ᵐ ω ∂P, ∀ i, Tendsto (fun t : ℝ≥0 =>
      (p.cumulative t z (D.paths ω) t i / t, p.drive t z (D.paths ω) i / t)) atTop
        (𝓝 (p.equilibrium j hj i, p.logSlope j i)) := by
  filter_upwards [D.excursion_sublinear] with ω hω
  let w := D.paths ω
  let B (t : ℝ≥0) := p.amplitude * p.excursion t w
  let U (t : ℝ≥0) := height z + B t
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hz : p.input z w 0 = z := by funext l; simp [input, Matrix.mulVec, dotProduct]
  have hb : Tendsto (fun t : ℝ≥0 => B t / t) atTop (𝓝 0) := by
    simpa only [B, w, mul_div_assoc, mul_zero] using hω.const_mul p.amplitude
  obtain ⟨C, hc, hC⟩ := p.scaled_bounds
  have he : Tendsto (fun t : ℝ≥0 => C * ((1 + U t + B t) / t)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht
    have h2 := (tendsto_const_nhds (x := height z)).div_atTop ht
    simpa only [U, add_div, zero_add, mul_zero] using ((h1.add (h2.add hb)).add hb).const_mul C
  intro i
  apply scaling_rates (b := fun _ => p.input z w) (x := fun t => p.cumulative t z w)
    hj hcut hc ht he _ _ i
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t ht'
    have ho := p.input_oscillation t z w
    have hB : 0 ≤ B t := mul_nonneg (by unfold amplitude; positivity) (norm_nonneg _)
    refine hC (p.cumulative_segment t z w) ht' (add_nonneg (norm_nonneg _) hB) hB ?_ ho
    intro s hs l
    have hle := ho s hs 0 (left_mem_Icc.mpr ht'.le) l
    rw [hz] at hle
    change p.input z w s l ≤ height z + B t
    change _ ≤ B t at hle
    linarith [le_height z l]
  · intro l
    rw [hz]
    exact tendsto_const_nhds.div_atTop ht

end Driver

private lemma linear_drift (h : p.BlockControl j V K η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (t : ℝ≥0), 2 + 4 / η ≤ (t : ℝ) → ∀ z w,
      V (p.drive t z w) ≤ max (V z - t / 4) (4 * K * t) + D * p.excursion t w := by
  have hk := h.large
  have hk0 : 0 < K := by linarith
  have he := h.small
  let D := K + (8 * K + 1) / η
  have hD : 0 < D := by unfold D; positivity
  have ha : 0 < p.amplitude := by unfold amplitude; positivity
  refine ⟨D * p.amplitude, mul_pos hD ha, ?_⟩
  intro t ht z w
  let B := p.amplitude * p.excursion t w
  have hb : 0 ≤ B := mul_nonneg ha.le (norm_nonneg _)
  have ht2 : (2 : ℝ) ≤ t := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) he]
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ho := p.input_oscillation t z w
  have hs := p.cumulative_segment t z w
  have hz : p.input z w 0 = z := by funext i; simp [input, Matrix.mulVec, dotProduct]
  have hinc := h.increase hs ht1 hb ho
  rw [hz] at hinc
  change V (p.drive t z w) - V z ≤ K * (1 + t + B) at hinc
  rw [mul_assoc D]
  change _ ≤ _ + D * B
  rcases le_or_gt (V z) (K * ((t : ℝ) - 1)) with hv | hv
  · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    have hd : K ≤ D := le_add_of_nonneg_right (by positivity)
    linarith [mul_le_mul_of_nonneg_right hd hb, mul_nonneg hk0.le t.coe_nonneg]
  apply le_trans _ (add_le_add_left (le_max_left _ _) _)
  rcases le_or_gt (1 + B) (η * ((t : ℝ) - 1)) with hgood | hbad
  · have heq : 1 + ((t : ℝ) - 1) = t := by ring
    have hh := h.decrease (T := (t : ℝ) - 1) (u := p.input z w) (q := p.cumulative t z w)
      (by rwa [heq]) (by linarith) hb (by rwa [heq]) hgood (by rwa [hz])
    rw [heq, hz] at hh
    change V (p.drive t z w) - V z ≤ _ at hh
    linarith [mul_nonneg hD.le hb]
  have h1 : 4 ≤ ((t : ℝ) - 2) * η := (div_le_iff₀ he).mp (by linarith)
  have h2 : η * t / 4 ≤ B := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (8 * K + 1) / η by positivity)
  have heq : ((8 * K + 1) / η) * (η * t / 4) = (8 * K + 1) * t / 4 := by field_simp
  rw [heq] at h3
  unfold D
  linarith [mul_le_mul_of_nonneg_left ht1 hk0.le]

/-- An exponential moment bound for log-level function `V` at positive exponent `a`
and a time `L ≥ 2`. For all times from `L` through `2L`, the expected weight `exp (a * V)`
at the endpoint is at most half the starting weight plus a fixed constant `b > 0`. -/
structure MomentBound (D : p.Driver P) (V : State p → ℝ) (a : ℝ) (L : ℝ≥0) (b : ℝ) : Prop where
  pos : 0 < a
  time : 2 ≤ (L : ℝ)
  offset : 0 < b
  bound : ∀ t : ℝ≥0, L ≤ t → t ≤ L + L → ∀ z,
    (∫⁻ y, ENNReal.ofReal (exp (a * V y)) ∂D.law t z) ≤
      ENNReal.ofReal (exp (a * V z) / 2 + b)

namespace Driver

variable (D : p.Driver P) [IsProbabilityMeasure P]

private lemma moment_step (h : p.BlockControl j V K η) :
    ∃ a : ℝ, 0 < a ∧ ∀ (t : ℝ≥0), 2 + 4 / η ≤ (t : ℝ) → ∀ z,
      (∫⁻ y, ENNReal.ofReal (exp (a * V y)) ∂D.law t z) ≤
        ENNReal.ofReal (4 * p.n * (exp (a * V z) * exp (-(a / 8 * t)) +
          exp ((4 * K + 1) * a * t))) := by
  obtain ⟨d, hd, hD⟩ := linear_drift h
  let a := 1 / (4 * d ^ 2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, ?_⟩
  intro t ht z
  have hη := h.small
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) ht
  let M := max (V z - (t : ℝ) / 4) (4 * K * t)
  have hm : Measurable (fun y => ENNReal.ofReal (exp (a * V y))) :=
    (continuous_const.mul h.continuous).rexp.measurable.ennreal_ofReal
  have hm' : Measurable (fun ω => p.drive t z (D.paths ω)) :=
    (p.drive_continuous t).measurable.comp (measurable_const.prodMk D.measurable)
  have hr : Measurable (fun ω => ENNReal.ofReal (exp (a * d * p.excursion t (D.paths ω)))) :=
    (measurable_const.mul
      ((p.excursion_continuous t).measurable.comp D.measurable)).exp.ennreal_ofReal
  rw [law, lintegral_map hm hm']
  apply le_trans (b := ∫⁻ ω, ENNReal.ofReal (exp (a * M)) *
    ENNReal.ofReal (exp (a * d * p.excursion t (D.paths ω))) ∂P)
  · apply lintegral_mono
    intro ω
    dsimp only
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    rw [mul_assoc a d, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hD t ht z (D.paths ω)) ha.le
  rw [lintegral_const_mul _ hr]
  apply (mul_le_mul_of_nonneg_left (D.excursion_moment (t := t) ht0 (mul_pos ha hd).le)
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (exp (a * M)) from bot_le)).trans
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (t : ℝ) * (a * d) ^ 2 / 2 = a / 8 * t := by
    unfold a
    field_simp
    ring
  rw [he]
  unfold M
  rcases le_total (4 * K * (t : ℝ)) (V z - (t : ℝ) / 4) with hl | hl
  · rw [max_eq_left hl]
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    apply exp_le_exp.mpr
    linarith
  rw [max_eq_right hl]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  apply exp_le_exp.mpr
  linarith [mul_pos ha ht0]

/-- A block control gives a positive exponential moment bound for a probability driver. -/
theorem moment_bound (h : p.BlockControl j V K η) : ∃ a L b, MomentBound D V a L b := by
  obtain ⟨a, ha, hm⟩ := D.moment_step h
  have htop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hexp : Tendsto (fun t : ℝ≥0 => 4 * (p.n : ℝ) * exp (-(a / 8 * t))) atTop (𝓝 0) := by
    have hlim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (htop.const_mul_atTop (by positivity : 0 < a / 8)))
    simpa [Function.comp_def] using hlim.const_mul (4 * (p.n : ℝ))
  obtain ⟨L, hL'⟩ := eventually_atTop.mp
    ((htop.eventually (eventually_ge_atTop (2 + 4 / η))).and
      (hexp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)))
  have hL := (hL' L le_rfl).1
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast (show 0 < p.n by have := p.hn; omega)
  have hk := h.large
  have hη := h.small
  let b := 4 * (p.n : ℝ) * exp ((4 * K + 1) * a * (L + L : ℝ≥0))
  refine ⟨a, L, b, ha, by linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hη],
    by unfold b; positivity, ?_⟩
  intro t ht htl z
  apply (hm t (hL.trans ht) z).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add, mul_left_comm]
  apply add_le_add
  · rw [show exp (a * V z) / 2 = exp (a * V z) * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left (hL' t ht).2.le (exp_pos _).le
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left htl
      (mul_nonneg (by linarith) ha.le))) (by positivity)

private lemma moment_all (h : p.BlockControl j V K η) {a b : ℝ} {L : ℝ≥0}
    (hb : MomentBound D V a L b) (z : State p) :
    ∀ᶠ t : ℝ≥0 in atTop, (∫⁻ y, ENNReal.ofReal (exp (a * V y)) ∂D.law t z) ≤
      ENNReal.ofReal (1 + 2 * b) := by
  let W (y : State p) := exp (a * V y)
  have hw : Measurable (fun y => ENNReal.ofReal (W y)) :=
    (continuous_const.mul h.continuous).rexp.measurable.ennreal_ofReal
  have hp := hb.offset
  have hl : 0 < (L : ℝ) := by linarith [hb.time]
  have hwz : 0 < W z := exp_pos _
  have bound (n : ℕ) (s : ℝ≥0) (hs : L ≤ s) (hs' : s ≤ L + L) :
      (∫⁻ y, ENNReal.ofReal (W y) ∂D.law (s + n • L) z) ≤
        ENNReal.ofReal (W z * (1 / 2) ^ n + 2 * b) := by
    induction n with
    | zero =>
      rw [zero_smul, add_zero, pow_zero, mul_one]
      apply (hb.bound s hs hs' z).trans
      apply ENNReal.ofReal_le_ofReal
      change W z / 2 + b ≤ _
      linarith
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, D.law_add,
        Measure.lintegral_bind (D.law_measurable L).aemeasurable hw.aemeasurable]
      apply (lintegral_mono (fun y => hb.bound L le_rfl (le_add_of_nonneg_right bot_le) y)).trans
      let c := ENNReal.ofReal (1 / 2)
      have he (y : State p) : ENNReal.ofReal (exp (a * V y) / 2 + b) =
          c * ENNReal.ofReal (W y) + ENNReal.ofReal b := by
        rw [ENNReal.ofReal_add (by positivity) hp.le]
        unfold W c
        rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_eq_div]
      simp_rw [he]
      have hcm : Measurable (fun y => c * ENNReal.ofReal (W y)) := measurable_const.mul hw
      rw [lintegral_add_left hcm, lintegral_const_mul c hw, lintegral_const,
        measure_univ, mul_one]
      apply (add_le_add_left (mul_le_mul_of_nonneg_left ih (show 0 ≤ c from bot_le)) _).trans
      unfold c
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hp.le]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      linarith
  have hpow : Tendsto (fun n : ℕ => W z * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (W z)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually_lt_const zero_lt_one)
  have htop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [htop.eventually (eventually_ge_atTop (((N : ℝ) + 1) * L))] with t ht
  let n := ⌊(t : ℝ) / L - 1⌋₊
  have hh : (N : ℝ) ≤ (t : ℝ) / L - 1 := by linarith [(le_div_iff₀ hl).mpr ht]
  have hn : N ≤ n := Nat.le_floor hh
  have h1 := Nat.floor_le (show 0 ≤ (t : ℝ) / L - 1 from (Nat.cast_nonneg _).trans hh)
  have h2 := Nat.lt_floor_add_one ((t : ℝ) / L - 1)
  change (n : ℝ) ≤ _ at h1
  change _ < (n : ℝ) + 1 at h2
  have h3 := (le_div_iff₀ hl).mp (show (n : ℝ) + 1 ≤ (t : ℝ) / L by linarith)
  have h4 := (div_lt_iff₀ hl).mp (show (t : ℝ) / L < n + 2 by linarith)
  let s : ℝ≥0 := ⟨(t : ℝ) - n * (L : ℝ), by linarith⟩
  have hs : L ≤ s := by change (L : ℝ) ≤ (t : ℝ) - _; linarith
  have hs' : s ≤ L + L := by change (t : ℝ) - _ ≤ (L : ℝ) + L; linarith
  have he : t = s + n • L := by
    rw [nsmul_eq_mul]
    apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
    exact (sub_add_cancel _ _).symm
  rw [he]
  exact (bound n s hs hs').trans (ENNReal.ofReal_le_ofReal (by linarith [hN n hn]))

/-- For a probability driver and a block control for the first `j` levels, one finite
bound on the absolute log levels below `j` works for every starting log vector at all
sufficiently late times, with failure probability at most the given positive tolerance. -/
theorem tight (h : p.BlockControl j V K η) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, ∀ᶠ t : ℝ≥0 in atTop,
      ENNReal.ofReal (1 - ε) ≤ D.law t z {y | ∀ i : Fin p.n, i.val < j → |y i| ≤ R} := by
  obtain ⟨a, L, b, hb⟩ := D.moment_bound h
  have hp := hb.pos
  have hk := zero_lt_one.trans_le h.large
  have ho := hb.offset
  let c := (1 + 2 * b) / ε
  have hc : 0 < c := by unfold c; positivity
  let W (y : State p) := ENNReal.ofReal (exp (a * V y))
  have hm : Measurable W := (continuous_const.mul h.continuous).rexp.measurable.ennreal_ofReal
  let S := {y | ENNReal.ofReal c ≤ W y}
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  refine ⟨K * (c / a), by positivity, fun z => ?_⟩
  filter_upwards [D.moment_all h hb z] with t ht
  have hprob : D.law t z S ≤ ENNReal.ofReal ε := by
    apply (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr hc).ne'
      ENNReal.ofReal_ne_top).trans
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mpr
    rw [← ENNReal.ofReal_mul hε.le, show ε * c = 1 + 2 * b by unfold c; field_simp]
    exact ht
  refine le_trans (b := D.law t z Sᶜ) ?_ (measure_mono (by
    intro y hy i hi
    have hlt : W y < ENNReal.ofReal c := lt_of_not_ge hy
    have hx : exp (a * V y) < c := lt_of_not_ge (fun e => hlt.not_ge (ENNReal.ofReal_le_ofReal e))
    apply (h.lower y i hi).trans
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [le_div_iff₀ hp]
    linarith [add_one_le_exp (a * V y)]))
  rw [prob_compl_eq_one_sub hS, ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hprob _

end Driver

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
