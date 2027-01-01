/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.LocalPolarCauchyOperator
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import MathlibExt.Topology.ContinuousMap.CompactlySupported.FixedSupport

/-!
# Smooth parameters for the local bar equation

Smooth compactly supported families vary smoothly in the sup norm. Applying this to translates
of the coefficient, not of the unknown, gives regularity of the solution of the integral
equation. The map taking a small coefficient to the solution at zero is complex differentiable.
-/

noncomputable section

namespace LocalBar

open Set Filter Topology Complex
open scoped ContDiff BoundedContinuousFunction

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ P] in
/-- Apply `BoundedContinuousFunction.continuous_supported_of_joint` on parameter neighborhoods
where a common closed disc contains the supports. -/
private theorem continuous_family (f : P → ℂ →ᵇ V) (hf : Continuous (fun p : P × ℂ => f p.1 p.2))
    (hs : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ z : ℂ, R < ‖z‖ → f y z = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨R, hR⟩ := hs x
  obtain ⟨s, hxs, h⟩ := hR.exists_mem
  let K := Metric.closedBall (0 : ℂ) R
  let F : s → BoundedContinuousFunction.Supported ℝ V K := fun y =>
    ⟨f y, fun z hz => h y y.property z (lt_of_not_ge (by simpa [K] using hz))⟩
  have hc : Continuous F := BoundedContinuousFunction.continuous_supported_of_joint ℝ V K
    (isCompact_closedBall _ _) F
    (hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hd : ContinuousOn f s := continuousOn_iff_continuous_domRestrict.mpr hc.subtype_val
  exact hd.continuousAt hxs

set_option backward.isDefEq.respectTransparency false in
private def assemble : (ℂ →ᵇ (P →L[ℝ] V)) →L[ℝ] P →L[ℝ] (ℂ →ᵇ V) := by
  let T : (ℂ →ᵇ (P →L[ℝ] V)) →ₗ[ℝ] P →L[ℝ] (ℂ →ᵇ V) :=
    { toFun := fun d =>
        LinearMap.mkContinuous
          { toFun := fun v => (ContinuousLinearMap.apply ℝ V v).compLeftContinuousBounded ℂ d
            map_add' := by
              intro v w
              ext z
              exact map_add (d z) v w
            map_smul' := by
              intro c v
              ext z
              exact map_smul (d z) c v }
          ‖d‖ (fun v => BoundedContinuousFunction.norm_le_of_nonempty.mpr fun z =>
            ((d z).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (d.norm_coe_le_norm z) (norm_nonneg v)))
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ℂ →ᵇ (P →L[ℝ] V))
    (F := P →L[ℝ] (ℂ →ᵇ V)) T 1 ?_
  intro d
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d) fun v => ?_
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun z => ?_
  exact ((d z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (d.norm_coe_le_norm z) (norm_nonneg v))

private theorem family_deriv (f : P → ℂ →ᵇ V) (d : P → ℂ →ᵇ (P →L[ℝ] V))
    (hd : Continuous d) (he : ∀ x z, HasFDerivAt (fun y => f y z) (d x z) x) (x : P) :
    HasFDerivAt f (assemble (d x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hd.continuousAt.eventually (Metric.ball_mem_nhds (d x) hε))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun z => ?_
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun w => f w z) (f' := fun w => d w z) (φ := d x z) (C := ε)
    (fun w _ => (he w z).hasFDerivWithinAt) (fun w hw =>
      ((d w - d x).norm_coe_le_norm z).trans
        (le_of_lt (by rw [← dist_eq_norm]; exact h w hw)))
    (Metric.mem_ball_self hδ) hy

/-- A jointly smooth family of bounded continuous functions on the plane is smooth in the
sup norm if, locally in the real normed parameter, all supports lie in one bounded disc. -/
public theorem smooth_family (f : P → ℂ →ᵇ V) (hf : ContDiff ℝ ∞ (fun p : P × ℂ => f p.1 p.2))
    (hs : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ z : ℂ, R < ‖z‖ → f y z = 0) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero => exact contDiff_zero.mpr (continuous_family f hf.continuous hs)
  | succ n ih =>
    let D := fun p : P × ℂ => (fderiv ℝ (fun q : P × ℂ => f q.1 q.2) p).comp
      (ContinuousLinearMap.inl ℝ P ℂ)
    have hD : ContDiff ℝ ∞ D :=
      (hf.fderiv_right (by simp)).clm_comp contDiff_const
    have he (x : P) (z : ℂ) : HasFDerivAt (fun y => f y z) (D (x, z)) x :=
      HasFDerivAt.comp (f := fun y : P => (y, z)) (g := fun q : P × ℂ => f q.1 q.2) x
        (hf.differentiable (by simp) (x, z)).hasFDerivAt (hasFDerivAt_prodMk_left x z)
    have hS (x : P) : ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ z : ℂ, R < ‖z‖ → D (y, z) = 0 := by
      obtain ⟨R, h⟩ := hs x
      refine ⟨R, ?_⟩
      filter_upwards [h.eventually_nhds] with y hy z hz
      exact (he y z).unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : V) y).congr_of_eventuallyEq
        (hy.mono fun w hw => hw z hz))
    have hb (x : P) : ∃ C, ∀ z : ℂ, ‖D (x, z)‖ ≤ C := by
      obtain ⟨R, hR⟩ := hS x
      have hc : HasCompactSupport (fun z => D (x, z)) := by
        apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
        intro z hz
        simpa using (le_of_not_gt fun h => hz (hR.self_of_nhds z h) : ‖z‖ ≤ R)
      exact hc.exists_bound_of_continuous
        (hD.continuous.comp (continuous_const.prodMk continuous_id))
    let d : P → ℂ →ᵇ (P →L[ℝ] V) := fun x => .ofNormedAddCommGroup (fun z => D (x, z))
      (hD.continuous.comp (continuous_const.prodMk continuous_id)) _ (hb x).choose_spec
    have hd : ContDiff ℝ n d := ih d hD hS
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨assemble ∘ d, assemble.contDiff.comp hd, family_deriv f d hd.continuous he⟩

variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

private def equation (b : ℂ →ᵇ R) : (ℂ →ᵇ R) →L[ℂ] (ℂ →ᵇ R) :=
  1 + cauchy.comp (ContinuousLinearMap.mul ℂ _ b)

private def solve (b : ℂ →ᵇ R) : ℂ →ᵇ R := (equation b).inverse 1

omit [CompleteSpace R] in
private theorem equation_smooth : ContDiff ℂ ∞ (equation (R := R)) := by
  exact contDiff_const.add
    (contDiff_const.clm_comp (ContinuousLinearMap.mul ℂ (ℂ →ᵇ R)).contDiff)

private theorem solve_smooth (b : ℂ →ᵇ R) (hb : (equation b).IsInvertible) :
    ContDiffAt ℂ ∞ solve b := by
  exact ((hb.contDiffAt_map_inverse (n := ∞)).comp b equation_smooth.contDiffAt).clm_apply
    contDiffAt_const

omit [CompleteSpace R] in
private theorem solve_eq (b : ℂ →ᵇ R) (hb : (equation b).IsInvertible) :
    1 = solve b + cauchy (b * solve b) :=
  hb.inverse_apply_eq.mp (show (equation b).inverse 1 = solve b from rfl)

omit [CompleteSpace R] in
private theorem solve_shift (b : ℂ →ᵇ R) (a : ℂ) (hb : (equation b).IsInvertible)
    (ha : (equation (shift a b)).IsInvertible) : solve (shift a b) = shift a (solve b) := by
  refine ha.inverse_apply_eq.mpr ?_
  change 1 = shift a (solve b) + cauchy (shift a (b * solve b))
  rw [cauchy_shift]
  exact congrArg (shift a) (solve_eq b hb)

/-- For a sufficiently small coefficient in a complex Banach algebra, return the solution at
zero of the bounded integral equation `q + K(bq) = 1`. -/
public def value (b : ℂ →ᵇ R) : R := solve b 0

/-- For bounded continuous coefficients on the plane in a complex Banach algebra, `value` is
complex smooth near zero in the sup norm and takes values in the units there. For such small
coefficients that are real smooth and supported in the closed disc of radius two, evaluating
`value` on translates solves the bar equation at zero. -/
public theorem value_spec : ∀ᶠ b : ℂ →ᵇ R in 𝓝 0, ContDiffAt ℂ ∞ value b ∧ IsUnit (value b) ∧
    (ContDiff ℝ ∞ (⇑b) → (∀ z : ℂ, 2 < ‖z‖ → b z = 0) →
      bar (fun a => value (shift a b)) 1 0 + b 0 * value b = 0) := by
  have he : equation (0 : ℂ →ᵇ R) = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.ext fun z => ?_
    change z + cauchy ((0 : ℂ →ᵇ R) * z) = z
    rw [zero_mul, map_zero, add_zero]
  have hi : (equation (0 : ℂ →ᵇ R)).IsInvertible := by
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩
  have hv (b : ℂ →ᵇ R) (h : (equation b).IsInvertible) : ContDiffAt ℂ ∞ value b :=
    (BoundedContinuousFunction.evalCLM (β := R) ℂ (0 : ℂ)).contDiff.contDiffAt.comp b
      (solve_smooth b h)
  have hunit : IsUnit (value (0 : ℂ →ᵇ R)) := by
    unfold value solve
    rw [he, ContinuousLinearMap.inverse_id]
    exact isUnit_one
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((equation_smooth (R := R)).continuous.continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ →ᵇ R) hδ,
    (hv 0 hi).continuousAt.eventually (Units.isOpen.eventually_mem hunit)] with b hb hu
  have hi' : (equation b).IsInvertible := hball b hb
  refine ⟨hv _ hi', hu, ?_⟩
  intro hf hs
  have ha (a : ℂ) : (equation (shift a b)).IsInvertible := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right] at hb ⊢
    exact lt_of_le_of_lt (b.norm_compContinuous_le _) hb
  have hs' : ContDiff ℝ ∞ (fun a => shift a b) := by
    refine smooth_family _ (hf.comp (contDiff_snd.add contDiff_fst)) ?_
    intro a
    refine ⟨2 + (‖a‖ + 1), ?_⟩
    filter_upwards [Metric.ball_mem_nhds a one_pos] with y hy z hz
    apply hs (z + y)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h := norm_le_norm_add_norm_sub a y
    rw [norm_sub_rev] at h
    have h' := norm_sub_norm_le z (-y)
    rw [norm_neg, sub_neg_eq_add] at h'
    linarith
  have heq : (fun a => value (shift a b)) = ⇑(solve b) := by
    funext a
    rw [value, solve_shift b a hi' (ha a)]
    change solve b (0 + a) = _
    rw [zero_add]
  have hq : ContDiff ℝ ∞ (⇑(solve b)) := by
    rw [← heq, contDiff_iff_contDiffAt]
    intro a
    exact ContDiffAt.comp (g := value (R := R)) (f := fun z => shift z b) a
      ((hv (shift a b) (ha a)).restrict_scalars ℝ) hs'.contDiffAt
  let g := b * solve b
  have hk : ⇑(cauchy g) = fun z => 1 - solve b z := by
    funext z
    exact eq_sub_of_add_eq' (congrArg (fun f : ℂ →ᵇ R => f z) (solve_eq b hi').symm)
  have hd : DifferentiableAt ℝ (⇑(cauchy g)) 0 := by
    rw [hk]
    exact (hq.differentiable (by simp) _).const_sub _
  have hbar := bar_cauchy g (hf.mul hq) (fun z hz => by
    change b z * _ = _
    rw [hs z hz, zero_mul]) hd
  rw [heq]
  change bar (⇑(solve b)) 1 0 + g 0 = 0
  rw [← hbar, hk]
  simp [bar, fderiv_const_sub, ← smul_add]
  abel

end LocalBar
