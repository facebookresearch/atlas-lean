/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.OneStep
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Short moves and local overlap

A fixed compact set of displacements in scaled coordinates carries a density bounded away
from zero uniformly over starts in a box. For overlap, the minimum of the two starting-point
Gaussian densities is dominated by either one, so its mass tends to one when a start moves
to the other.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

open MathlibExt.Probability.Diffusion
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Real Frozen
open scoped NNReal Matrix.Norms.Operator

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)} {R : ℝ}

private theorem continuous_noise (hd : StandingAssumptions d) : Continuous (noise S d) := by
  have cp := (lip_point S).continuous
  have cg (i : Fin 3) := (hd.noise_lipschitz i).continuous
  apply continuous_matrix
  intro i j
  exact (((cg _).comp cp).mul ((cg _).comp cp)).mul continuous_const

set_option maxHeartbeats 500000 in
-- Elaborating the minimum on a product of two boxes indexed by the face exceeds the default.
private theorem lower (hd : StandingAssumptions d) (hr : 0 ≤ R) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : S → ℝ, ‖v‖ ≤ R → ∀ z : S → ℝ, ‖z‖ ≤ 4 →
      m ≤ density (noise S d v) 1 0 z := by
  let K := (closedBall (0 : S → ℝ) R) ×ˢ (closedBall (0 : S → ℝ) 4)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hn : K.Nonempty := ⟨(0, 0), mem_closedBall_self hr, mem_closedBall_self (by norm_num)⟩
  have h : ContinuousOn (fun q : (S → ℝ) × (S → ℝ) => density (noise S d q.1) 1 0 q.2) K :=
    continuous_density ((continuous_noise hd).comp continuous_fst).continuousOn
      (fun _ _ => noise_pos S hd _) continuousOn_const (fun _ _ => one_pos)
      continuousOn_const continuousOn_snd
  obtain ⟨⟨u, w⟩, _, hm⟩ := hk.exists_isMinOn hn h
  refine ⟨_, density_pos (noise_pos S hd u) one_pos 0 w, fun v hv z hz => ?_⟩
  exact hm (show (v, z) ∈ K from ⟨by simpa [mem_closedBall] using hv,
    by simpa [mem_closedBall] using hz⟩)

private theorem ball_mass (hd : StandingAssumptions d) (hr : 0 ≤ R) :
    ∃ p : ℝ, 0 < p ∧ ∀ (s : ℝ), 0 < s → ∀ (v y : S → ℝ), ‖v‖ ≤ R → dist v y ≤ 3 * s →
      ∃ f : (S → ℝ) → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ z, |f z| ≤ 1) ∧
        (∀ z, f z ≤ (ball y s).indicator (fun _ => (1 : ℝ)) z) ∧
        p ≤ ∫ z, f (v + s • z) * density (noise S d v) 1 0 z := by
  obtain ⟨m, hm, h⟩ := lower (S := S) hd hr
  let B := ball (0 : S → ℝ) (1 / 2)
  have hvB : 0 < volume B := measure_ball_pos volume _ (by norm_num)
  have hB : volume B ≠ ⊤ := measure_ball_ne_top
  refine ⟨m * volume.real B, mul_pos hm (ENNReal.toReal_pos hvB.ne' hB), ?_⟩
  intro s hs v y hv hy
  obtain ⟨f, hf, hz, hk, hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall y (s / 2)) (isOpen_ball (x := y) (ε := s)).isClosed_compl
    (disjoint_compl_right.mono_left (closedBall_subset_ball (half_lt_self hs)))
  refine ⟨f, f.continuous, hk, fun z => (abs_of_nonneg (hb z).1).trans_le (hb z).2, ?_, ?_⟩
  · intro z
    by_cases he : z ∈ ball y s
    · rw [indicator_of_mem he]
      exact (hb z).2
    · rw [indicator_of_notMem he]
      exact le_of_eq (hz (show z ∈ (ball y s)ᶜ from he))
  let a := s⁻¹ • (y - v)
  have ha : ‖a‖ ≤ 3 := by
    rw [dist_comm, dist_eq_norm] at hy
    unfold a
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_comm]
    exact hy
  let g := fun z => f (v + s • z) * density (noise S d v) 1 0 z
  have hp := noise_pos S hd v
  have hi : Integrable (density (noise S d v) 1 0) :=
    Integrable.of_integral_ne_zero (by rw [integral_density hp one_pos]; exact one_ne_zero)
  have hgi : Integrable g := hi.bdd_mul
    (f.continuous.comp (show Continuous (fun z => v + s • z) by fun_prop)).aestronglyMeasurable
    (c := 1) (.of_forall fun z => (abs_of_nonneg (hb _).1).trans_le (hb _).2)
  change m * volume.real B ≤ ∫ z, g z
  rw [← integral_add_left_eq_self g a]
  refine le_trans (setIntegral_ge_of_const_le_real measurableSet_ball hB ?_
    (hgi.comp_add_left a).integrableOn) (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun z => mul_nonneg (hb _).1 (density_pos hp one_pos _ _).le)
      (hgi.comp_add_left a))
  intro z hz'
  have hzn : ‖z‖ < 1 / 2 := by simpa [B, mem_ball] using hz'
  have he : v + s • (a + z) = y + s • z := by
    rw [smul_add, show s • a = y - v from smul_inv_smul₀ hs.ne' _, ← add_assoc,
      add_sub_cancel]
  have he' : f (y + s • z) = 1 := by
    apply hf
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
    linarith [mul_lt_mul_of_pos_left hzn hs]
  simp only [g, he, he', one_mul]
  exact h v hv _ ((norm_add_le _ _).trans (by linarith))

variable [Nonempty S]

/-- From any state in a fixed face box of nonnegative radius, a diffusion satisfying the
standing assumptions has a common positive lower bound on the probability of being in a
prescribed open log ball of radius `s` at time `s²` if its center is within `3s` of the start.
This holds for all sufficiently small positive `s` and nonempty faces. -/
public theorem small_move (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hr : 0 ≤ R) : ∃ p : ℝ, 0 < p ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ x ∈ box S R, ∀ y : S → ℝ, dist (chart S x) y ≤ 3 * s →
        p ≤ (P x).real {ω | chart S (ω (s ^ 2).toNNReal) ∈ ball y s} := by
  obtain ⟨p, hpos, h⟩ := ball_mass (S := S) hd hr
  obtain ⟨C, hc, h₁⟩ := one_step (S := S) hd hp hr
  have := hp.probability
  refine ⟨p / 2, half_pos hpos, ?_⟩
  have t : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    t.eventually (gt_mem_nhds (half_pos hpos))] with s hs hs1 hcs
  change 0 < s at hs
  change s < 1 at hs1
  intro x hx y hy
  obtain ⟨f, hf, hk, hb, hle, hm⟩ := h s hs _ _ (mem_box.mp hx).2 hy
  have ht : (s ^ 2).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg s), NNReal.coe_one]
    exact pow_le_one₀ hs.le hs1.le
  have e := h₁ _ (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)) ht x hx f hf hk hb
  rw [Real.coe_toNNReal _ (sq_nonneg s), sqrt_sq hs.le] at e
  have hm' : (∫ ω, f (chart S (ω (s ^ 2).toNNReal)) ∂P x) ≤
      (P x).real {ω | chart S (ω (s ^ 2).toNNReal) ∈ ball y s} := by
    let Z := fun ω : Trajectory => chart S (ω (s ^ 2).toNNReal)
    have hz : Measurable Z := (measurable_chart S).comp (continuous_eval_const _).measurable
    have hm := hz measurableSet_ball (t := ball y s)
    have hi : Integrable (fun ω => f (Z ω)) (P x) :=
      Integrable.of_bound (hf.measurable.comp hz).aestronglyMeasurable 1 (.of_forall fun _ => hb _)
    have e := integral_mono hi ((integrable_const (1 : ℝ)).indicator hm) (by
      intro ω
      by_cases hω : Z ω ∈ ball y s
      · rw [indicator_of_mem (show ω ∈ Z ⁻¹' ball y s from hω)]
        exact (le_abs_self _).trans (hb _)
      · rw [indicator_of_notMem (show ω ∉ Z ⁻¹' ball y s from hω)]
        exact (hle (Z ω)).trans_eq (indicator_of_notMem hω _))
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at e
    exact e
  linarith [(abs_le.mp e).1]

omit [Nonempty S] in
private theorem near_density (hd : StandingAssumptions d) {s : ℝ} (hs : 0 < s) (v : S → ℝ) :
    Tendsto (fun w => ∫ z, |density (noise S d w) s w z - density (noise S d v) s v z|)
      (𝓝 v) (𝓝 0) := by
  let p := fun w z => density (noise S d w) s w z
  have hpos (w z) : 0 < p w z := density_pos (noise_pos S hd w) hs _ _
  have mass (w) : (∫ z, p w z) = 1 := integral_density (noise_pos S hd w) hs w
  have hi (w) : Integrable (p w) := Integrable.of_integral_ne_zero (by rw [mass]; norm_num)
  have cp (w) : Continuous (p w) := continuous_fixed (noise_pos S hd w) hs w
  have cm (w) : Continuous fun z => min (p w z) (p v z) := (cp w).min (cp v)
  have hm (w z) : ‖min (p w z) (p v z)‖ ≤ p v z := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hpos _ _).le (hpos _ _).le)]
    exact min_le_right _ _
  have h : Tendsto (fun w => ∫ z, min (p w z) (p v z)) (𝓝 v) (𝓝 (∫ z, p v z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (p v)
      (.of_forall fun w => (cm w).aestronglyMeasurable) (.of_forall fun w => .of_forall (hm w))
      (hi v) (.of_forall fun z => ?_)
    have c : Continuous fun w => p w z := continuousOn_univ.mp
      (continuous_density (continuous_noise hd).continuousOn (fun _ _ => noise_pos S hd _)
        continuousOn_const (fun _ _ => hs) continuousOn_id continuousOn_const)
    simpa using (c.tendsto v).min (tendsto_const_nhds (x := p v z))
  have e (w) : (∫ z, |p w z - p v z|) = 1 + 1 - 2 * ∫ z, min (p w z) (p v z) := by
    have g (z) : |p w z - p v z| = p w z + p v z - 2 * min (p w z) (p v z) := by
      cases le_total (p w z) (p v z) with
      | inl hl => rw [min_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl)]; ring
      | inr hl => rw [min_eq_right hl, abs_of_nonneg (sub_nonneg.mpr hl)]; ring
    have hmin := (hi v).mono' (cm w).aestronglyMeasurable (.of_forall (hm w))
    have i : Integrable fun z => p w z + p v z := (hi w).add (hi v)
    simp only [g]
    rw [integral_sub i (hmin.const_mul 2), integral_add (hi w) (hi v), mass, mass,
      integral_const_mul]
  rw [mass] at h
  change Tendsto (fun w => ∫ z, |p w z - p v z|) _ _
  simp only [e]
  have hh := (h.const_mul 2).const_sub (1 + 1)
  norm_num at hh ⊢
  exact hh

private theorem compare (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0, 0 < T → T ≤ 1 → ∀ x ∈ box S R,
      ∀ (f : (S → ℝ) → ℝ), Continuous f → (∀ z, |f z| ≤ 1) →
        |(∫ ω, f (chart S (ω T)) ∂P x) -
          ∫ z, f z * density (noise S d (chart S x)) (√T) (chart S x) z| ≤ C * √T := by
  obtain ⟨C, hc, h⟩ := one_step (S := S) hd hp hr
  have := hp.probability
  refine ⟨C, hc, ?_⟩
  intro T ht ht' x hx f hf hb
  let v := chart S x
  let p := density (noise S d v) (√(T : ℝ)) v
  let X := fun ω : Trajectory => chart S (ω T)
  have hs : 0 < √(T : ℝ) := by positivity
  have hm : Measurable X := (measurable_chart S).comp (continuous_eval_const T).measurable
  have hip : Integrable p := Integrable.of_integral_ne_zero
    ((integral_density (noise_pos S hd v) hs v).trans_ne one_ne_zero)
  have hct : Continuous p := continuous_fixed (noise_pos S hd v) hs v
  have g (n : ℕ) := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : S → ℝ) n) isClosed_empty (disjoint_empty _)
  choose χ hχ _ hk h₀ using g
  let F := fun n z => χ n z * f z
  have hF (n) : Continuous (F n) := (χ n).continuous.mul hf
  have hB (n z) : |F n z| ≤ 1 := by
    unfold F
    rw [abs_mul, abs_of_nonneg (h₀ n z).1]
    exact (mul_le_of_le_one_right (h₀ n z).1 (hb z)).trans (h₀ n z).2
  have hlim (z) : Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with n hn
    have he : χ n z = 1 := hχ n (show z ∈ closedBall 0 (n : ℝ) by simpa [mem_closedBall])
    simp [F, he]
  have h₁ : Tendsto (fun n => ∫ ω, F n (X ω) ∂P x) atTop (𝓝 (∫ ω, f (X ω) ∂P x)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hF n).measurable.comp hm).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun ω => hB n (X ω)) (.of_forall fun ω => hlim (X ω))
  have h₂ : Tendsto (fun n => ∫ z, F n z * p z) atTop (𝓝 (∫ z, f z * p z)) := by
    refine tendsto_integral_of_dominated_convergence p
      (fun n => ((hF n).mul hct).aestronglyMeasurable) hip
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => (hlim z).mul_const _)
    have hp' : 0 < p z := density_pos (noise_pos S hd v) hs v z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp']
    exact mul_le_of_le_one_left hp'.le (hB n z)
  refine le_of_tendsto' (h₁.sub h₂).abs fun n => ?_
  have e := h T ht ht' x hx (F n) (hF n) ((hk n).mul_right (f' := f)) (hB n)
  rw [← Frozen.rescale (F n) (chart S x) hs] at e
  exact e

/-- Under the diffusion and standing hypotheses, for each `ε > 0` and each point of a
nonempty log face there are a positive time and an open ball at that point on which the
expected values of any continuous log payoff of absolute value at most one differ between
any two starting points by at most `ε`. -/
public theorem local_overlap (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (v : S → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ states S, chart S x ∈ ball v r → ∀ y ∈ states S, chart S y ∈ ball v r →
        ∀ f : (S → ℝ) → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
        |(∫ ω, f (chart S (ω T)) ∂P x) - ∫ ω, f (chart S (ω T)) ∂P y| ≤ ε := by
  obtain ⟨C, hc, h⟩ := compare (S := S) hd hp (R := ‖v‖ + 1) (by positivity)
  have ht : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
  have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1 ∧ C * s < ε / 4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
      ht.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with s h₀ h₁ h₂
    exact ⟨h₀, h₁, h₂⟩
  obtain ⟨s, hs, h₁, hε⟩ := hu.exists
  let T := (s ^ 2).toNNReal
  have hw : (T : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  have ht₁ : T ≤ 1 := by
    rw [← NNReal.coe_le_coe, hw, NNReal.coe_one]
    exact pow_le_one₀ hs.le h₁.le
  have hpos : 0 < T := Real.toNNReal_pos.mpr (sq_pos_of_pos hs)
  let p := fun w => density (noise S d w) s w
  have hi (w) : Integrable (p w) := Integrable.of_integral_ne_zero
    ((integral_density (noise_pos S hd w) hs w).trans_ne one_ne_zero)
  have hn := (near_density hd hs v).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨T, hpos, min r 1, lt_min hr one_pos, ?_⟩
  intro x hx hx' y hy hy' f hf hb
  have hf' : ∀ᵐ z, ‖f z‖ ≤ 1 := .of_forall hb
  let g := fun w => ∫ z, f z * p w z
  let J := fun x => ∫ ω, f (chart S (ω T)) ∂P x
  have e (z) (hz : z ∈ states S) (hz' : chart S z ∈ ball v (min r 1)) :
      |J z - g v| ≤ ε / 2 := by
    let w := chart S z
    rw [mem_ball, lt_min_iff] at hz'
    have hz₀ : z ∈ box S (‖v‖ + 1) := mem_box.mpr ⟨hz, by
      have hd' := dist_triangle (chart S z) v 0
      rw [dist_zero_right, dist_zero_right] at hd'
      linarith [hz'.2]⟩
    have h₂ := h T hpos ht₁ z hz₀ f hf hb
    rw [hw, sqrt_sq hs.le] at h₂
    have h₃ : |g w - g v| ≤ ε / 4 := by
      have hdist : (∫ u, |p w u - p v u|) < ε / 4 := hr' (mem_ball.mpr hz'.1)
      unfold g
      rw [← integral_sub ((hi w).bdd_mul hf.aestronglyMeasurable hf')
        ((hi v).bdd_mul hf.aestronglyMeasurable hf'), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((hi w).sub (hi v)).abs (.of_forall fun u => ?_)).trans
        hdist.le
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb u)
    exact (abs_sub_le _ (g w) _).trans ((add_le_add h₂ h₃).trans (by linarith))
  exact (abs_sub_le _ (g v) _).trans ((add_le_add (e x hx hx')
    ((abs_sub_comm _ _).trans_le (e y hy hy'))).trans_eq (add_halves ε))

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Face
