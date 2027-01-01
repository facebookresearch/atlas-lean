/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Geometry.TorusCollapse.Christoffel

/-!
# Equilibrium propagation

Fix a data point. The parameter `θ` and influence `β` vary jointly. The state is the local
continuation of a stationary point, not an arbitrary choice between different local minima.
`exists_branch` constructs this continuation. `gradient` identifies two limits in the
continuous dual of the parameter space.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Neuroscience.EquilibriumPropagation

open Filter ContinuousLinearMap
open scoped Topology

variable {P S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {E C : P × S → ℝ}

/-- **Total energy.** At parameters `θ` and influence `β`, add `β` times the cost to the
internal energy, with the input and target fixed.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §2, Eq. (3) (not read; unverified). -/
def totalEnergy (E C : P × S → ℝ) (z : P × ℝ) (s : S) : ℝ := E (z.1, s) + z.2 * C (z.1, s)

/-- **Stable equilibrium.** The state derivative of the total energy vanishes at `s` and its
state Hessian is strictly positive on all nonzero directions.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §§3.2–3.3, Theorem 1 (not read; unverified). -/
def IsEquilibrium (E C : P × S → ℝ) (z : P × ℝ) (s : S) : Prop :=
  fderiv ℝ (totalEnergy E C z) s = 0 ∧
    ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ (totalEnergy E C z)) s v v

/-- **Local equilibrium branch.** The state `u` is `C¹` at `(θ,0)` and gives a stable
stationary point for all nearby parameters and influences, including zero.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §§3.2–3.3, Theorem 1 and Appendix A (not read; unverified). -/
def IsBranch (E C : P × S → ℝ) (θ : P) (u : P × ℝ → S) : Prop :=
  ContDiffAt ℝ 1 u (θ, 0) ∧ ∀ᶠ z in 𝓝 (θ, (0 : ℝ)), IsEquilibrium E C z (u z)

private theorem smooth_totalEnergy (hE : ContDiff ℝ 2 E) (hC : ContDiff ℝ 2 C) :
    ContDiff ℝ 2 (Function.uncurry (totalEnergy E C)) := by
  unfold Function.uncurry totalEnergy
  fun_prop

-- Holding the state fixed gives the derivative of the reduced energy along a stationary
-- branch. This derivative is itself differentiable, although the branch need only be C¹.
private theorem envelope {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : X × S → ℝ} {u : X → S} {x : X} (hH : ContDiff ℝ 2 H) (hu : ContDiffAt ℝ 1 u x)
    (hs : ∀ᶠ z in 𝓝 x, fderiv ℝ (fun y => H (z, y)) (u z) = 0) :
    let D := fun z => fderiv ℝ H (z, u z) ∘L inl ℝ X S
    (∀ᶠ z in 𝓝 x, HasFDerivAt (fun w => H (w, u w)) (D z) z) ∧ DifferentiableAt ℝ D x := by
  constructor
  · filter_upwards [hs, hu.eventually (by simp)] with z hz hzu
    have hd := (hH.differentiable (by decide) (z, u z)).hasFDerivAt
    have hzero : fderiv ℝ H (z, u z) ∘L inr ℝ X S = 0 :=
      (hd.comp (u z) (hasFDerivAt_prodMk_right z (u z))).fderiv.symm.trans hz
    refine (hd.comp z ((hasFDerivAt_id z).prodMk
      (hzu.differentiableAt one_ne_zero).hasFDerivAt)).congr_fderiv ?_
    ext v
    have hv := DFunLike.congr_fun hzero (fderiv ℝ u z v)
    change fderiv ℝ H (z, u z) (v, fderiv ℝ u z v) = fderiv ℝ H (z, u z) (v, 0)
    rw [show (v, fderiv ℝ u z v) = (v, (0 : S)) + (0, fderiv ℝ u z v) by simp, map_add]
    exact add_eq_left.mpr hv
  · have hg := (hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    exact ((hg _).comp x (differentiableAt_id.prodMk (hu.differentiableAt one_ne_zero))).clm_comp
      (differentiableAt_const _)

private theorem tilt_derivative (hE : ContDiff ℝ 2 E) (hC : ContDiff ℝ 2 C) {θ : P}
    {u : P × ℝ → S} (hu : IsBranch E C θ u) :
    let J := fun t => C (t, u (t, 0))
    DifferentiableAt ℝ J θ ∧ HasDerivAt
      (fun b => fderiv ℝ (fun t => totalEnergy E C (t, b) (u (θ, b))) θ) (fderiv ℝ J θ) 0 := by
  let H := Function.uncurry (totalEnergy E C)
  let D := fun z => fderiv ℝ H (z, u z) ∘L inl ℝ (P × ℝ) S
  have hH := smooth_totalEnergy hE hC
  obtain ⟨hred, hd⟩ := envelope (H := H) hH hu.1 (hu.2.mono fun _ h => h.1)
  have hpart (z : P × ℝ) : HasFDerivAt (fun w => totalEnergy E C w (u z)) (D z) z := by
    have hg := (hH.differentiable (by decide) (z, u z)).hasFDerivAt
    exact hg.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (u z))
  have hcost (t : P) : D (t, 0) (0, 1) = C (t, u (t, 0)) := by
    have h := (hpart (t, 0)).comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))
    exact h.unique (by
      simpa only [one_mul, totalEnergy, Function.comp_def] using
        (((hasDerivAt_id' (0 : ℝ)).mul_const (C (t, u (t, 0)))).const_add (E (t, u (t, 0)))))
  let J := fun t => C (t, u (t, 0))
  have hJ := (hd.hasFDerivAt.comp θ (f := fun t : P => (t, (0 : ℝ)))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ (0 : ℝ))).clm_apply
    (hasFDerivAt_const ((0 : P), (1 : ℝ)) θ)
  have heq : (fun t => D (t, 0) (0, 1)) = J := funext hcost
  change HasFDerivAt (fun t => D (t, 0) (0, 1)) _ θ at hJ
  rw [heq] at hJ
  refine ⟨hJ.differentiableAt, ?_⟩
  have hb := (hd.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id' (0 : ℝ)))).clm_comp
      (hasDerivAt_const (0 : ℝ) (inl ℝ P ℝ))
  refine (hb.congr_of_eventuallyEq (Eventually.of_forall fun b =>
    ((hpart (θ, b)).comp θ (hasFDerivAt_prodMk_left θ b)).fderiv)).congr_deriv ?_
  rw [hJ.fderiv]
  ext v
  simpa using second_derivative_symmetric_of_eventually hred hd.hasFDerivAt (0, 1) (v, 0)

private theorem eventually_positive [FiniteDimensional ℝ S] {X : Type*} [TopologicalSpace X]
    {B : X → S →L[ℝ] S →L[ℝ] ℝ} {x : X} (hc : ContinuousAt B x)
    (hp : ∀ v ≠ 0, 0 < B x v v) : ∀ᶠ y in 𝓝 x, ∀ v ≠ 0, 0 < B y v v := by
  have hu : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : S) 1, 0 < B y v v := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have h : ContinuousAt (fun q : X × S => B q.1 q.2 q.2) (x, v) :=
      ((hc.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact continuousAt_const.eventually_lt h (hp v (by rintro rfl; simp at hv))
  filter_upwards [hu] with y hy v hv
  have hn := norm_pos_iff.mpr hv
  have h := hy (‖v‖⁻¹ • v) (by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

/-- **Local continuation of a free equilibrium.** For `C²` internal energy and cost and a
complete real parameter space and finite-dimensional real state space, each stable equilibrium
at `(θ,0)` lies on a local `C¹` branch of stable equilibria.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §§3.2–3.3, Theorem 1 and Appendix A (not read; unverified). -/
theorem exists_branch [CompleteSpace P] [FiniteDimensional ℝ S]
    (hE : ContDiff ℝ 2 E) (hC : ContDiff ℝ 2 C)
    {θ : P} {s : S} (hs : IsEquilibrium E C (θ, 0) s) :
    ∃ u, IsBranch E C θ u ∧ u (θ, 0) = s := by
  let G := fun q : (P × ℝ) × S => fderiv ℝ (totalEnergy E C q.1) q.2
  have hG : ContDiff ℝ 1 G := by
    refine ContDiff.fderiv (f := fun q : (P × ℝ) × S => totalEnergy E C q.1)
      (g := Prod.snd) ?_ contDiff_snd (m := 2) (by norm_num)
    unfold Function.uncurry totalEnergy
    fun_prop
  let B := fun q => fderiv ℝ G q ∘L inr ℝ (P × ℝ) S
  have hB (z : P × ℝ) (y : S) : B (z, y) = fderiv ℝ (fderiv ℝ (totalEnergy E C z)) y := by
    have hd := (hG.differentiable one_ne_zero (z, y)).hasFDerivAt
    exact (hd.comp y (hasFDerivAt_prodMk_right z y)).fderiv.symm
  have hp : ∀ v ≠ 0, 0 < B ((θ, 0), s) v v := by rw [hB]; exact hs.2
  have hi := MathlibExt.Geometry.TorusCollapse.invertible_of_pos hp
  have h₀ := hG.contDiffAt (x := ((θ, 0), s))
  let u := h₀.implicitFunction one_ne_zero hi
  have hu : ContDiffAt ℝ 1 u (θ, 0) := h₀.contDiffAt_implicitFunction one_ne_zero hi
  have hu₀ : u (θ, 0) = s := h₀.implicitFunction_apply_self one_ne_zero hi
  refine ⟨u, ⟨hu, ?_⟩, hu₀⟩
  have hc : ContinuousAt B ((θ, 0), s) :=
    (h₀.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have ht : Tendsto (fun z => (z, u z)) (𝓝 (θ, 0)) (𝓝 ((θ, 0), s)) := by
    rw [← hu₀]
    exact (continuousAt_id.prodMk_nhds hu.continuousAt)
  filter_upwards [h₀.eventually_apply_implicitFunction one_ne_zero hi,
    ht.eventually (eventually_positive hc hp)] with z hz hpos
  exact ⟨hz.trans hs.1, by rw [← hB]; exact hpos⟩

/-- **Equilibrium propagation gradient formula.** Fix the data, `C²` internal energy `E` and
cost `C`, and a local equilibrium branch `u` through influence zero at parameter `θ`. The
objective `J` evaluates `C` at the free equilibrium. Its derivative is the two-sided limit of
the difference quotients of the partial parameter derivative of `totalEnergy`, holding the
state fixed in each partial derivative. Using `E` instead gives the same limit minus the
direct parameter derivative of `C` at the free state. Both limits are in operator norm.

Source: B. Scellier and Y. Bengio, *Equilibrium Propagation: Bridging the Gap between
Energy-Based Models and Backpropagation*, Frontiers in Computational Neuroscience 11:24
(2017), §§3.2–3.3, Eqs. (20)–(21), Theorem 1 (not read; unverified). -/
theorem gradient (hE : ContDiff ℝ 2 E) (hC : ContDiff ℝ 2 C) {θ : P} {u : P × ℝ → S}
    (hu : IsBranch E C θ u) :
    let J := fun t => C (t, u (t, 0))
    let dF := fun b => fderiv ℝ (fun t => totalEnergy E C (t, b) (u (θ, b))) θ
    let dE := fun b => fderiv ℝ (fun t => E (t, u (θ, b))) θ
    DifferentiableAt ℝ J θ ∧
      Tendsto (fun b : ℝ => b⁻¹ • (dF b - dF 0)) (𝓝[≠] 0) (𝓝 (fderiv ℝ J θ)) ∧
      Tendsto (fun b : ℝ => b⁻¹ • (dE b - dE 0)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ J θ - fderiv ℝ (fun t => C (t, u (θ, 0))) θ)) := by
  intro J dF dE
  obtain ⟨hJ, hF⟩ := tilt_derivative hE hC hu
  have hlim : Tendsto (fun b : ℝ => b⁻¹ • (dF b - dF 0)) (𝓝[≠] 0) (𝓝 (fderiv ℝ J θ)) := by
    simpa only [zero_add] using hF.tendsto_slope_zero
  refine ⟨hJ, hlim, ?_⟩
  let dC := fun b => fderiv ℝ (fun t => C (t, u (θ, b))) θ
  have hc : ContinuousAt dC 0 := by
    have he : dC = fun b => fderiv ℝ C (θ, u (θ, b)) ∘L inl ℝ P S := by
      funext b
      have hd := (hC.differentiable (by decide) (θ, u (θ, b))).hasFDerivAt
      exact (hd.comp θ (hasFDerivAt_prodMk_left θ (u (θ, b)))).fderiv
    rw [he]
    have hu' : ContinuousAt (fun b => u (θ, b)) 0 :=
      hu.1.continuousAt.comp (f := fun b => (θ, b)) (by fun_prop)
    exact ((hC.continuous_fderiv (by decide)).continuousAt.comp
      (continuousAt_const.prodMk_nhds hu')).clm_comp continuousAt_const
  refine (hlim.sub (hc.continuousWithinAt (s := {0}ᶜ))).congr' ?_
  have hsplit (b : ℝ) : dF b = dE b + b • dC b := by
    have he := (hE.differentiable (by decide) (θ, u (θ, b))).hasFDerivAt
    have hc' := (hC.differentiable (by decide) (θ, u (θ, b))).hasFDerivAt
    have ht := hasFDerivAt_prodMk_left (𝕜 := ℝ) θ (u (θ, b))
    exact ((he.comp θ ht).differentiableAt.hasFDerivAt.add
      ((hc'.comp θ ht).differentiableAt.hasFDerivAt.const_mul b)).fderiv
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : b ≠ 0 := hb
  simp only [hsplit, zero_smul, add_zero, add_sub_right_comm (dE b), smul_add,
    inv_smul_smul₀ hb', add_sub_cancel_right]

end Domains.Biology.Neuroscience.EquilibriumPropagation
