/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Exit
public import MathlibExt.Probability.Diffusion.StoppedKernel

/-!
# Testing the stopped log process against the Gaussian at a destination
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted.Face

open MathlibExt.Probability.Diffusion
open MeasureTheory ProbabilityTheory Filter Topology Set Metric Real Frozen
open scoped NNReal Matrix.Norms.Operator

variable {d : KolmogorovData} {P : Kernel State Trajectory} {S : Finset (Fin 3)}
  [Nonempty S] {R : ℝ} {x : State} {T : ℝ≥0} {u : ℝ} {τ : Trajectory → ℝ≥0}
  {a : (S → ℝ) → Matrix S S ℝ}

private theorem time_deriv (A : Matrix S S ℝ) (hA : A.PosDef) (v y : S → ℝ)
    {t : ℝ} (ht : t < u) : HasDerivAt (fun t => density A (√(u - t)) v y)
      (residual A 0 0 (√(u - t)) v y) t := by
  have h := heat hA (sqrt_pos.mpr (sub_pos.mpr ht)) v y
  rw [sq_sqrt (sub_nonneg.mpr ht.le)] at h
  have h₁ := h.comp t ((hasDerivAt_id' t).const_sub u)
  simp only [Frozen.residual, Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero, zero_sub, sq_sqrt (sub_nonneg.mpr ht.le), h.deriv]
  simpa only [Function.comp_def, mul_neg, mul_one] using h₁

omit [Nonempty S] in
private theorem combine (d : KolmogorovData) (ha : EqOn a (noise S d) (closedBall 0 R))
    (hx : x ∈ box S R) (s : ℝ) (y : S → ℝ) :
    residual (a y) 0 0 s (chart S x) y +
        generator d (fun z => density (a y) s (logs S z) y) x =
      residual (a y) (a (chart S x)) (drift S d (chart S x)) s (chart S x) y := by
  have hz : chart S x ∈ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right]
    exact (mem_box.mp hx).2
  have e := generator_logs d (mem_box.mp hx).1 (smooth (a y) s y)
  simp only [Function.comp_def] at e
  rw [e, ha hz]
  simp only [Frozen.residual, Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero, zero_sub, chart]
  ring

private theorem mean (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : EqOn a (noise S d) (closedBall 0 R)) (ca : Continuous a)
    (pa : ∀ z, (a z).PosDef) (hu : (T : ℝ) < u)
    (hτ : IsStoppingTime trajectoryFiltration fun ω => (τ ω : WithTop ℝ≥0))
    (ht : ∀ ω, τ ω ≤ T) (hx : ∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ box S R) (y : S → ℝ) :
    (∫ ω, compensated a (drift S d) u (chart S x)
      (fun t => chart S (ω t.toNNReal)) (τ ω) y ∂P x) = 0 := by
  let s (r : ℝ) := √(u - r)
  let φ := fun t z => density (a y) (s t) (logs S z) y
  let ψ := fun t z => residual (a y) 0 0 (s t) (logs S z) y
  let I := Icc (0 : ℝ) (T : ℝ)
  let L := I ×ˢ box S R
  have cs : ContinuousOn (fun q : ℝ × State => s q.1) L := by unfold s; fun_prop
  have hpos (q : ℝ × State) (hq : q ∈ L) : 0 < s q.1 :=
    sqrt_pos.mpr (sub_pos.mpr (hq.1.2.trans_lt hu))
  have cz : ContinuousOn (fun q : ℝ × State => chart S q.2) L := by
    exact (continuous_chart S).comp continuousOn_snd
      (show MapsTo Prod.snd L (states S) from fun _ h => (mem_box.mp h.2).1)
  have cf : ContinuousOn (fun q : ℝ × State => φ q.1 (coordinates q.2)) L :=
    continuous_density continuousOn_const (fun _ _ => pa y) cs hpos cz continuousOn_const
  have cp : ContinuousOn (fun q : ℝ × State => ψ q.1 (coordinates q.2)) L :=
    continuous_residual continuousOn_const (fun _ _ => pa y) cs hpos cz continuousOn_const
      continuousOn_const continuousOn_const
  have cr : ContinuousOn (fun q : ℝ × State => residual (a y) (a (chart S q.2))
      (drift S d (chart S q.2)) (s q.1) (chart S q.2) y) L :=
    continuous_residual continuousOn_const (fun _ _ => pa y) cs hpos cz continuousOn_const
      (ca.comp_continuousOn cz) ((continuous_drift S hd).comp_continuousOn cz)
  have cg : ContinuousOn (fun q : ℝ × State => generator d (φ q.1) q.2) L := by
    refine (cr.sub cp).congr fun q hq => ?_
    exact (eq_sub_iff_add_eq'.mpr (combine d ha hq.2 _ y))
  have hk := compact_box S R
  have hi : coordinates '' box S R ⊆ region S := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_region (mem_box.mp hz).1
  have h := stopped_time_test hd hp hk (open_region S) hi hτ ht hx
    (φ := φ) (ψ := ψ) (fun t _ => (smooth (a y) (s t) y).comp_contDiffOn (smooth_logs S))
    (fun t ht z _ => time_deriv _ (pa y) (chart S z) y (ht.2.trans_lt hu)) cf cp cg
  refine Eq.trans (integral_congr_ae ?_) h.2
  filter_upwards [hp.initial x, hx] with ω hω hw
  simp only [compensated, φ, ψ, s, chart, Real.toNNReal_coe, hω, sub_zero]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le (τ ω).coe_nonneg] at hr
  have hb : r.toNNReal ≤ τ ω := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
    exact hr.2
  exact (combine d ha (hw _ hb) _ y).symm

/-- For a Kolmogorov diffusion under the standing assumptions on a nonempty face, let a
Lipschitz extension of the log covariance from a closed box take values in a compact set `K`
of positive definite matrices. Assume the nonnegative Lipschitz bound also bounds the drift
on the box. For any start and stopping time at most `T` through which the trajectory stays
in the box almost surely, take a continuous compactly supported payoff of absolute value at
most one. Its Gaussian average at remaining time `u − τ` with `u > T` is integrable. Its mean
differs from the initial average at time `u` by at most `2 C √u` for one common `C ≥ 0`. -/
public theorem stopped_average (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    {K : Set (Matrix S S ℝ)} (hk : IsCompact K) (hK : ∀ A ∈ K, A.PosDef)
    (hmem : ∀ z, a z ∈ K) {L : ℝ} (hl : 0 ≤ L) (hlip : ∀ z y, ‖a z - a y‖ ≤ L * ‖z - y‖)
    (ha : EqOn a (noise S d) (closedBall 0 R))
    (hb : ∀ z ∈ closedBall 0 R, ‖drift S d z‖ ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : State) (T : ℝ≥0) (u : ℝ), (T : ℝ) < u →
      ∀ (τ : Trajectory → ℝ≥0), (IsStoppingTime trajectoryFiltration
        fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
      (∀ᵐ ω ∂P x, ∀ t ≤ τ ω, ω t ∈ box S R) →
      ∀ (f : (S → ℝ) → ℝ), Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
      let m := fun ω => average a f (√(u - τ ω)) (chart S (ω (τ ω)))
      Integrable m (P x) ∧ |(∫ ω, m ω ∂P x) - average a f (√u) (chart S x)| ≤ 2 * C * √u := by
  have := hp.probability
  obtain ⟨C, hc, h⟩ := stopped_bound (Ω := Trajectory) hk hK hmem hl hlip
    (continuous_drift S hd) (isCompact_closedBall 0 R) hb
  refine ⟨C, hc, ?_⟩
  intro x T u hu τ hτ ht hx f hf hs hf'
  let Z := fun (ω : Trajectory) (t : ℝ) => chart S (ω t.toNNReal)
  have ca : Continuous a := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hl⟩) ?_).continuous
    intro z y
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip z y
  have hm : Measurable τ := by
    refine measurable_of_Iic fun s => ?_
    have he := (trajectoryFiltration.le s) _ (hτ s)
    simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using he
  have mz : Measurable (Function.uncurry Z) := by
    have c : Continuous (fun p : Trajectory × ℝ => p.1 p.2.toNNReal) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    exact (measurable_chart S).comp c.measurable
  have hw : ∀ᵐ ω ∂P x, ContinuousOn (Z ω) (Icc 0 (τ ω : ℝ)) ∧
      ∀ t ∈ Icc 0 (τ ω : ℝ), Z ω t ∈ closedBall 0 R := by
    filter_upwards [hx] with ω hω
    have e (t : ℝ) (ht' : t ∈ Icc 0 (τ ω : ℝ)) : ω t.toNNReal ∈ box S R := by
      apply hω
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht'.1]
      exact ht'.2
    refine ⟨(continuous_chart S).comp (ω.continuous.comp continuous_real_toNNReal).continuousOn
      (fun t ht' => (mem_box.mp (e t ht')).1), ?_⟩
    intro t ht'
    rw [mem_closedBall, dist_zero_right]
    exact (mem_box.mp (e t ht')).2
  have e := h (P x) (chart S x) T u hu Z (fun ω => (τ ω : ℝ)) hm.coe_nnreal_real
    (fun ω => ⟨(τ ω).coe_nonneg, NNReal.coe_le_coe.mpr (ht ω)⟩) mz hw
    (mean hd hp ha ca (fun z => hK _ (hmem z)) hu hτ ht hx) f hf hs hf'
  simpa only [Z, Real.toNNReal_coe] using e

end WantedExt.Biology.StochasticRockPaperScissorsWanted.Face
