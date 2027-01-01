/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Graph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sine product on the open square

Cut off as a function of the value of the sine product, rather than the distance to each
edge. The transition takes place where the value is small, keeping the gradient bounded.
-/

open MeasureTheory Set Filter Topology Function Metric Real InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The open square `(0,π) × (0,π)` in the Euclidean plane. -/
@[expose] public def square : Set E := {x | x 0 ∈ Ioo 0 π ∧ x 1 ∈ Ioo 0 π}

/-- The global smooth function `(x,y) ↦ sin x sin y`, before restriction. -/
@[expose] public def sine (x : E) : ℝ := sin (x 0) * sin (x 1)

/-- The square of side `π` is open. -/
public lemma square_open : IsOpen square :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- The square of side `π` is bounded. -/
public lemma square_bounded : Bornology.IsBounded square := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * π, fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff,
    Real.norm_of_nonneg hx.1.1.le, Real.norm_of_nonneg hx.2.1.le]
  refine ⟨by positivity, ?_⟩
  have h₀ := pow_le_pow_left₀ hx.1.1.le hx.1.2.le 2
  have h₁ := pow_le_pow_left₀ hx.2.1.le hx.2.2.le 2
  nlinarith

/-- The square of side `π` is convex. -/
public lemma square_convex : Convex ℝ square := by
  intro x hx y hy a b ha hb h
  exact ⟨convex_Ioo (0 : ℝ) π hx.1 hy.1 ha hb h, convex_Ioo (0 : ℝ) π hx.2 hy.2 ha hb h⟩

/-- The square of side `π` is connected and nonempty. -/
public lemma square_connected : IsConnected square := by
  have hx : π / 2 ∈ Ioo (0 : ℝ) π := ⟨half_pos pi_pos, half_lt_self pi_pos⟩
  exact square_convex.isConnected ⟨WithLp.toLp 2 (fun _ => π / 2), hx, hx⟩

/-- The sine product is positive at every point of the open square. -/
public lemma sine_pos {x : E} (hx : x ∈ square) : 0 < sine x :=
  mul_pos (sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2) (sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2)

/-- The sine product is smooth throughout the plane. -/
public lemma sine_smooth : ContDiff ℝ ∞ sine :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sin).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sin)

/-- The two partial derivatives of the sine product. -/
public lemma sine_partials (x : E) :
    fderiv ℝ sine x e₀ = cos (x 0) * sin (x 1) ∧
    fderiv ℝ sine x e₁ = sin (x 0) * cos (x 1) := by
  have hd (i : Fin 2) : HasFDerivAt (fun y : E => sin (y i))
      (cos (x i) • EuclideanSpace.proj i) x := (EuclideanSpace.proj i).hasFDerivAt.sin
  have e : fderiv ℝ sine x = _ := ((hd 0).mul (hd 1)).fderiv
  rw [e]
  simp [mul_comm]

private lemma edge {x : E} (hx : x ∈ closure square) (hn : x ∉ square) : sine x = 0 := by
  have h (i : Fin 2) (hi : ∀ y ∈ square, y i ∈ Ioo (0 : ℝ) π) : x i ∈ Icc (0 : ℝ) π :=
    closure_minimal (show square ⊆ (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Icc 0 π from
      fun y hy => Ioo_subset_Icc_self (hi y hy))
      (isClosed_Icc.preimage (EuclideanSpace.proj i).continuous) hx
  have e (t : ℝ) (ht : t ∈ Icc (0 : ℝ) π) (ht' : t ∉ Ioo (0 : ℝ) π) : sin t = 0 := by
    rcases ht.1.eq_or_lt with he|he
    · rw [← he, sin_zero]
    rcases ht.2.eq_or_lt with he'|he'
    · rw [he', sin_pi]
    exact (ht' ⟨he, he'⟩).elim
  unfold sine
  by_cases h₀ : x 0 ∈ Ioo (0 : ℝ) π
  · rw [e _ (h 1 (fun _ hy => hy.2)) (fun h₁ => hn ⟨h₀, h₁⟩), mul_zero]
  · rw [e _ (h 0 (fun _ hy => hy.1)) h₀, zero_mul]

private def approx (n : ℕ) : E → ℝ :=
  square.indicator (fun x => sine x * smoothTransition (n * sine x - 1))

private lemma approx_test (n : ℕ) : IsTestFunctionOn square (approx n) := by
  have hs : support (approx n) ⊆ square := support_indicator_subset
  have ht : tsupport (approx n) ⊆ square := by
    have hp : tsupport (approx n) ⊆ {x | 1 ≤ n * sine x} := by
      refine closure_minimal ?_ (isClosed_le continuous_const
        (continuous_const.mul sine_smooth.continuous))
      intro x hx
      exact le_of_not_gt fun h => hx (by rw [approx, indicator_of_mem (hs hx),
        smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero])
    intro x hx
    by_contra hn
    have he := edge (closure_mono hs hx) hn
    have hl : (1 : ℝ) ≤ n * sine x := hp hx
    norm_num [he] at hl
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    HasCompactSupport.of_support_subset_isCompact square_bounded.isCompact_closure
      (hs.trans subset_closure), ht⟩
  by_cases hx : x ∈ square
  · have hc : ContDiff ℝ ∞ (fun y => sine y * smoothTransition (n * sine y - 1)) :=
      sine_smooth.mul (smoothTransition.contDiff.comp
        ((contDiff_const.mul sine_smooth).sub contDiff_const))
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [square_open.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · exact (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (ht h))

private lemma approx_bound : ∃ C : ℝ, ∀ n x, ‖gradient (approx n) x‖ ≤ C := by
  have hd : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := square_bounded.isCompact_closure.exists_bound_of_continuousOn
    (sine_smooth.continuous_fderiv (by simp)).continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hb : 0 ≤ B := by
    obtain ⟨x, hx⟩ := square_connected.nonempty
    exact (norm_nonneg _).trans (hB x (subset_closure hx))
  refine ⟨(1 + 2 * M) * B, fun n x => ?_⟩
  rw [← (toDual ℝ E).norm_map, toDual_gradient]
  by_cases hx : x ∈ square
  · let f (t : ℝ) := t * smoothTransition (n * t - 1)
    have e : approx n =ᶠ[𝓝 x] f ∘ sine := by
      filter_upwards [square_open.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    have hfx := ((hd.differentiable (by simp)) (n * sine x - 1)).hasDerivAt
    have hfn : HasDerivAt f (smoothTransition (n * sine x - 1) +
        n * sine x * deriv smoothTransition (n * sine x - 1)) (sine x) := by
      have he := ((hasDerivAt_id' (sine x)).const_mul (n : ℝ)).sub_const 1
      have hmul := (hasDerivAt_id' (sine x)).mul
        (hfx.comp (sine x) (h := fun t : ℝ => n * t - 1) he)
      simp only [one_mul, mul_one, comp_apply] at hmul
      convert! hmul using 1
      ring
    have hle : ‖smoothTransition (n * sine x - 1) +
        n * sine x * deriv smoothTransition (n * sine x - 1)‖ ≤ 1 + 2 * M := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_of_nonneg (smoothTransition.nonneg _)]
        exact smoothTransition.le_one _
      · by_cases h : n * sine x ≤ 2
        · have hnon : 0 ≤ n * sine x := mul_nonneg (Nat.cast_nonneg _) (sine_pos hx).le
          rw [norm_mul, Real.norm_of_nonneg hnon]
          exact mul_le_mul h (hM _ ⟨by linarith, by linarith⟩) (norm_nonneg _) (by norm_num)
        · have h' : smoothTransition =ᶠ[𝓝 (n * sine x - 1)] fun _ => 1 := by
            filter_upwards [lt_mem_nhds (by linarith : 1 < n * sine x - 1)] with t ht
            exact smoothTransition.one_of_one_le ht.le
          rw [h'.deriv_eq, deriv_const', mul_zero, norm_zero]
          positivity
    rw [e.fderiv_eq, (hfn.comp_hasFDerivAt x
      ((sine_smooth.differentiable (by simp)) x).hasFDerivAt).fderiv, norm_smul]
    exact mul_le_mul hle (hB x (subset_closure hx)) (norm_nonneg _) (by positivity)
  · rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport (approx n) from
      fun h => hx ((approx_test n).2.2 h)), norm_zero]
    positivity

private lemma approx_limit (x : E) : ∀ᶠ n in atTop,
    approx n x = square.indicator sine x ∧
    gradient (approx n) x = square.indicator (gradient sine) x := by
  by_cases hx : x ∈ square
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (sine_pos hx)).eventually (eventually_gt_atTop 2)] with n hn
    have hc : Continuous (fun y => (n : ℝ) * sine y) := continuous_const.mul sine_smooth.continuous
    have e : approx n =ᶠ[𝓝 x] sine := by
      filter_upwards [square_open.mem_nhds hx, hc.continuousAt.eventually (lt_mem_nhds hn)]
        with y hy hy'
      rw [approx, indicator_of_mem hy, smoothTransition.one_of_one_le (by linarith), mul_one]
    exact ⟨e.eq_of_nhds, e.gradient_eq⟩
  · refine Eventually.of_forall fun n => ?_
    have e := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (approx n) from
      fun ht => hx ((approx_test n).2.2 ht))
    rw [e.eq_of_nhds, e.gradient_eq]
    simp [hx, gradient]

private lemma supported_limit {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : ℕ → E → Y) (F : E → Y) (u : ℕ → Lp Y 2 (volume : Measure E))
    (hu : ∀ n, u n =ᵐ[volume] f n) (hc : Continuous F) (hs : ∀ n, support (f n) ⊆ square)
    (hb : ∃ C, ∀ n x, ‖f n x‖ ≤ C)
    (ht : ∀ x, ∀ᶠ n in atTop, f n x = square.indicator F x) :
    ∃ w : Lp Y 2 (volume : Measure E), w =ᵐ[volume] square.indicator F ∧ Tendsto u atTop (𝓝 w) := by
  obtain ⟨C, hC⟩ := hb
  have hfin : volume square ≠ ⊤ := square_bounded.measure_lt_top.ne
  have hme := square_open.measurableSet
  have hbound (x) : ‖square.indicator F x‖ ≤ C := by
    obtain ⟨n, hn⟩ := (ht x).exists
    rw [← hn]
    exact hC _ _
  have hF : MemLp (square.indicator F) 2 := by
    rw [memLp_indicator_iff_restrict hme.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict square) := ⟨by simpa using hfin.lt_top⟩
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hme] with x hx
    simpa [hx] using hbound x
  let w := hF.toLp _
  have hw : w =ᵐ[volume] square.indicator F := hF.coeFn_toLp
  have e (n) : ‖u n - w‖ ^ 2 = ∫ x, ‖f n x - square.indicator F x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) w, hu n, hw] with x hx hy hz
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hy, hz]
  have hl : Tendsto (fun n => ‖u n - w‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [e]
    rw [← integral_zero E ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (square.indicator (fun _ => (C + C) ^ 2))
      (fun n => ?_) ((integrableOn_const hfin).integrable_indicator hme)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((((Lp.memLp (u n)).ae_eq (hu n)).sub hF).norm.integrable_sq).aestronglyMeasurable
    · by_cases hx : x ∈ square
      · rw [indicator_of_mem hx (fun _ => (C + C) ^ 2), Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hC n x) (hbound x))) 2
      · have hz : f n x = 0 := by by_contra h; exact hx (hs n h)
        simp [hz, hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht x] with n hn
      simp [hn]
  refine ⟨w, hw, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt

/-- The sine product and its gradient, each extended by zero off the open square, define a
Dirichlet pair there. -/
public lemma sine_pair : ∃ (u : H) (g : V), (u, g) ∈ dirichlet square ∧
    u =ᵐ[volume] square.indicator sine ∧ g =ᵐ[volume] square.indicator (gradient sine) := by
  choose f G hf hg using fun n => test_lift (approx_test n)
  have hs n := (subset_tsupport _).trans (approx_test n).2.2
  have hb : ∃ C, ∀ n x, ‖approx n x‖ ≤ C := by
    refine ⟨1, fun n x => ?_⟩
    unfold approx
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (smoothTransition.le_one _)).trans ?_
    unfold sine
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)
  obtain ⟨u, hu, tu⟩ := supported_limit approx sine f hf sine_smooth.continuous hs hb
    (fun x => (approx_limit x).mono fun _ e => e.1)
  have hc : Continuous (gradient sine) :=
    (toDual ℝ E).symm.continuous.comp (sine_smooth.continuous_fderiv (by simp))
  have hs' (n) : support (gradient (approx n)) ⊆ square := by
    intro x hx
    by_contra h
    have e := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (approx n) from
      fun ht => h ((approx_test n).2.2 ht))
    exact hx (by rw [e.gradient_eq]; simp [gradient])
  obtain ⟨g, he, tg⟩ := supported_limit (fun n => gradient (approx n)) (gradient sine) G hg hc hs'
    approx_bound (fun x => (approx_limit x).mono fun _ e => e.2)
  refine ⟨u, g, (testPairs square).isClosed_topologicalClosure.mem_of_tendsto
    (tu.prodMk_nhds tg) (Eventually.of_forall fun n => (testPairs square).le_topologicalClosure
      (show (f n, G n) ∈ testPairs square from ⟨approx n, approx_test n, hf n, hg n⟩)), hu, he⟩

end MathlibExt.Analysis.TwoPhaseSquare
