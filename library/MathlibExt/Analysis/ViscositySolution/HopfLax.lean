/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Function
import MathlibExt.Analysis.Convex.SubgradientAtMinimizer
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-!
# The Hopf–Lax formula

We minimize over velocities in a fixed compact ball to get both continuity up to time zero
and a minimizing straight line. Going backwards from a contact point, any velocity gives
an inequality for an upper test, and the minimizing velocity gives the reverse inequality
for a lower test.
-/

namespace MathlibExt.Analysis.ViscositySolutionWanted

open Filter Topology Set Metric MathlibExt.Analysis.ViscositySolution

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : (E →L[ℝ] ℝ) → ℝ} {L g : E → ℝ}

-- Outside a compact set the linear term is dominated by the Hamiltonian.
private lemma dual_bddAbove (hH : Continuous H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop) (v : E) :
    BddAbove (range fun p : E →L[ℝ] ℝ => p v - H p) := by
  have hout : ∀ᶠ p in cocompact (E →L[ℝ] ℝ), p v - H p ≤ 0 := by
    filter_upwards [hsuper.eventually_gt_atTop ‖v‖] with p hp
    have hp0 : 0 < ‖p‖ := by
      by_contra! hz
      rw [le_antisymm hz (norm_nonneg p), div_zero] at hp
      exact (norm_nonneg v).not_gt hp
    have h := (lt_div_iff₀ hp0).mp hp
    rw [mul_comm] at h
    exact sub_nonpos.mpr ((le_abs_self _).trans ((p.le_opNorm v).trans h.le))
  obtain ⟨S, hS, he⟩ := mem_cocompact.mp hout
  have hc : Continuous (fun p : E →L[ℝ] ℝ => p v - H p) := by fun_prop
  obtain ⟨C, hC⟩ := hS.bddAbove_image hc.continuousOn
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p ∈ S
  · exact le_max_of_le_left (hC (mem_image_of_mem _ hp))
  · exact le_max_of_le_right (he hp)

-- Apply the constrained subgradient theorem on the singleton {p}. Finite-dimensional
-- reflexivity turns the resulting supporting functional on the dual into a velocity.
private lemma supporting_velocity [FiniteDimensional ℝ E] (hconv : ConvexOn ℝ univ H)
    (hH : Continuous H) (p : E →L[ℝ] ℝ) :
    ∃ v : E, (⨆ q : E →L[ℝ] ℝ, q v - H q) ≤ p v - H p := by
  obtain ⟨f, hf, -⟩ := hconv.exists_subgradient_of_isMinOn_sub hH (convex_singleton p) 0
    (mem_singleton p) (by intro q hq; obtain rfl := mem_singleton_iff.mp hq; exact le_rfl)
  let F : Module.Dual ℝ (Module.Dual ℝ E) :=
    f.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let v := (Module.evalEquiv ℝ E).symm F
  have hv (q : E →L[ℝ] ℝ) : q v = f q :=
    Module.apply_evalEquiv_symm_apply ℝ E q.toLinearMap F
  refine ⟨v, ciSup_le fun q => ?_⟩
  have h := hf q
  rw [map_sub] at h
  rw [hv, hv]
  linarith

private lemma convex_lagrangian
    (hdual : ∀ (p : E →L[ℝ] ℝ) (v : E), p v - H p ≤ ⨆ q : E →L[ℝ] ℝ, q v - H q) :
    ConvexOn ℝ univ (fun v : E => ⨆ p : E →L[ℝ] ℝ, p v - H p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ciSup_le fun p => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hdual p x) ha,
    mul_le_mul_of_nonneg_left (hdual p y) hb, congrArg (· * H p) hab]

private noncomputable def value (L g : E → ℝ) (q : E × ℝ) : ℝ :=
  ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)

-- A straight path of any prescribed velocity gives an upper bound. The lower bounds on
-- L and g ensure that this is an infimum in ℝ.
private lemma value_le (hdual : ∀ (p : E →L[ℝ] ℝ) (v : E), p v - H p ≤ L v)
    (hgb : ∃ C, ∀ x, |g x| ≤ C) (x : E) {t : ℝ} (ht : 0 < t) (v : E) :
    value L g (x, t) ≤ t * L v + g (x - t • v) := by
  obtain ⟨C, hC⟩ := hgb
  have hb : BddBelow (range fun y => t * L (t⁻¹ • (x - y)) + g y) := by
    refine ⟨t * (0 - H 0) + -C, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hdual 0 _) ht.le) (abs_le.mp (hC y)).1
  simpa only [value, sub_sub_cancel, inv_smul_smul₀ ht.ne'] using ciInf_le hb (x - t • v)

-- On the dual ball of radius K + 1 the Hamiltonian is bounded above by some C, so
-- L(v) ≥ (K + 1)‖v‖ - C. Beyond the cutoff even the zero velocity does at least as well.
private lemma velocity_cutoff [FiniteDimensional ℝ E] (hH : Continuous H)
    (hdual : ∀ (p : E →L[ℝ] ℝ) (v : E), p v - H p ≤ L v)
    {K : NNReal} (hg : LipschitzWith K g) :
    ∃ S : Set E, IsCompact S ∧ 0 ∈ S ∧ ∀ (x : E) (t : ℝ), 0 < t → ∀ v ∉ S,
      t * L 0 + g x ≤ t * L v + g (x - t • v) := by
  let r : ℝ := K + 1
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) r).bddAbove_image hH.continuousOn
  refine ⟨closedBall 0 (max 0 (C + L 0)), isCompact_closedBall _ _,
    mem_closedBall_self (le_max_left _ _), ?_⟩
  intro x t ht v hv
  rw [mem_closedBall, dist_zero_right, not_le] at hv
  obtain ⟨p, hp, hpv⟩ := exists_dual_vector'' ℝ v
  have hpr : r • p ∈ closedBall (0 : E →L[ℝ] ℝ) r := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hp
  have hd := hdual (r • p) v
  rw [smul_apply, smul_eq_mul, hpv, RCLike.ofReal_real_eq_id] at hd
  have hl : L 0 + K * ‖v‖ ≤ L v := by
    dsimp [r] at hd
    linarith only [hd, hC (mem_image_of_mem H hpr), (le_max_right _ _).trans hv.le]
  have hdist := hg.norm_sub_le x (x - t • v)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_eq_abs] at hdist
  linarith only [mul_le_mul_of_nonneg_left hl ht.le, (le_abs_self _).trans hdist]

-- The continuous envelope over the cutoff ball agrees with the value for t > 0. At t = 0
-- we use the envelope, not the infimum over starting points with the convention 0⁻¹ = 0.
private lemma value_regular [FiniteDimensional ℝ E] (hH : Continuous H)
    (hdual : ∀ (p : E →L[ℝ] ℝ) (v : E), p v - H p ≤ L v) (hL : Continuous L)
    {K : NNReal} (hg : LipschitzWith K g)
    (hub : ∀ (x : E) {t : ℝ}, 0 < t → ∀ v, value L g (x, t) ≤ t * L v + g (x - t • v)) :
    ContinuousOn (value L g) (univ ×ˢ Ioi 0) ∧
      (∀ x : E, Tendsto (value L g) (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x))) ∧
      ∀ (x : E) {t : ℝ}, 0 < t → ∃ v, value L g (x, t) = t * L v + g (x - t • v) := by
  obtain ⟨S, hS, h0, hcut⟩ := velocity_cutoff hH hdual hg
  let cost (q : E × ℝ) (v : E) := q.2 * L v + g (q.1 - q.2 • v)
  let U (q : E × ℝ) := sInf (cost q '' S)
  have hc : Continuous (Function.uncurry cost) := by
    have := hg.continuous
    unfold Function.uncurry cost
    fun_prop
  have hU : Continuous U := hS.continuous_sInf hc
  have hmin (q : E × ℝ) := hS.exists_sInf_image_eq_and_le ⟨0, h0⟩
    (show Continuous (cost q) from hc.comp (Continuous.prodMk_right q)).continuousOn
  have heq : EqOn (value L g) U (univ ×ˢ Ioi 0) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    change 0 < t at ht
    obtain ⟨v, -, hv, hle⟩ := hmin (x, t)
    change value L g (x, t) = sInf (cost (x, t) '' S)
    rw [hv]
    refine le_antisymm (hub x ht v) (le_ciInf fun y => ?_)
    let w := t⁻¹ • (x - y)
    have hy : x - t • w = y := by simp [w, ht.ne']
    have hw : cost (x, t) v ≤ cost (x, t) w := by
      by_cases h : w ∈ S
      · exact hle w h
      · apply (hle 0 h0).trans
        simpa only [cost, smul_zero, sub_zero] using hcut x t ht w h
    simpa only [cost, hy] using hw
  refine ⟨hU.continuousOn.congr heq, fun x => ?_, fun x t ht => ?_⟩
  · obtain ⟨v, -, hv, -⟩ := hmin (x, 0)
    have hx : U (x, 0) = g x := by simpa [U, cost] using hv
    apply (tendsto_nhdsWithin_of_tendsto_nhds (hU.tendsto' _ _ hx)).congr'
    exact eventually_mem_nhdsWithin.mono fun q hq => (heq hq).symm
  · obtain ⟨v, -, hv, -⟩ := hmin (x, t)
    exact ⟨v, (heq (show (x, t) ∈ univ ×ˢ Ioi 0 from ⟨trivial, ht⟩)).trans hv⟩

-- Concatenate the minimizing path to the earlier point with a segment of velocity v.
-- Replacing this broken line by the straight path can only lower the cost.
private lemma value_backward (hL : ConvexOn ℝ univ L)
    (hub : ∀ (x : E) {t : ℝ}, 0 < t → ∀ v, value L g (x, t) ≤ t * L v + g (x - t • v))
    (hmin : ∀ (x : E) {t : ℝ}, 0 < t → ∃ v, value L g (x, t) = t * L v + g (x - t • v))
    (x v : E) {t r : ℝ} (ht : 0 < t) (hr : r < 0) (hs : 0 < t + r) :
    value L g (x, t) + r * L v ≤ value L g (x + r • v, t + r) := by
  obtain ⟨w, hw⟩ := hmin (x + r • v) hs
  let z := (-r / t) • v + ((t + r) / t) • w
  have hz : x - t • z = x + r • v - (t + r) • w := by
    rw [show t • z = (-r) • v + (t + r) • w by
      unfold z
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']]
    rw [neg_smul]
    abel
  have hc := hL.2 (mem_univ v) (mem_univ w) (div_nonneg (neg_nonneg.mpr hr.le) ht.le)
    (div_nonneg hs.le ht.le) (by rw [← add_div]; simp [ht.ne'])
  change L z ≤ -r / t * L v + (t + r) / t * L w at hc
  have hcost := mul_le_mul_of_nonneg_left hc ht.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ht.ne', ← mul_assoc,
    mul_div_cancel₀ _ ht.ne'] at hcost
  have hu := hub x ht z
  rw [hz] at hu
  rw [hw]
  linarith only [hu, hcost]

-- Approach the test point along the straight line with velocity v, from earlier times.
private lemma backward_test (x v : E) {t : ℝ} (ht : 0 < t) {φ : E × ℝ → ℝ}
    {p : E × ℝ →L[ℝ] ℝ} (hφ : HasFDerivAt φ p (x, t)) :
    Tendsto (fun r : ℝ => (x + r • v, t + r)) (𝓝[<] 0) (𝓝[univ ×ˢ Ioi 0] (x, t)) ∧
    Tendsto (fun r : ℝ => (φ (x + r • v, t + r) - φ (x, t)) / r) (𝓝[<] 0)
      (𝓝 (p (0, 1) + p.comp (ContinuousLinearMap.inl ℝ E ℝ) v)) := by
  constructor
  · have hopen : IsOpen ((univ : Set E) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    rw [hopen.nhdsWithin_eq (show (x, t) ∈ univ ×ˢ Ioi 0 from ⟨trivial, ht⟩)]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  · have hp : p (v, 1) = p (0, 1) + p.comp (ContinuousLinearMap.inl ℝ E ℝ) v := by
      change p (v, 1) = p (0, 1) + p (v, 0)
      rw [← map_add]
      simp
    rw [← hp]
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, inv_mul_eq_div] using
      (hφ.hasLineDerivAt (v, 1)).tendsto_slope_zero_left

end

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Hopf–Lax formula** (Hopf 1965, Lax 1957; Calder, *Lecture notes on viscosity
solutions*, 2024, §6.2, which defers the full proof to Evans, *Partial Differential Equations*,
Chapter 10). Let `H` be a convex superlinear Hamiltonian on the dual `E*` of a
finite-dimensional real inner product space (`H(p)/‖p‖ → ∞`), `L(v) = sup_p (p v - H(p))` its
Legendre transform, and `g` bounded and Lipschitz. Then
`u(x, t) = inf_y (t L((x - y)/t) + g(y))`
is a viscosity solution of `u_t + H(D_x u) = 0` on `E × (0, ∞)` (the gradient of a function on
`E × ℝ` is a functional `p`, with time component `p (0, 1)` and space component `p ∘ inl`), and
`u(x, t) → g(x)` as `(x', t) → (x, 0)` with `t > 0`. Under these hypotheses `L` and `u` are real
valued. Calder also states that `u` is the unique viscosity solution; uniqueness is not part of
this statement. -/
theorem hopfLax_isViscositySolution (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) (hgLip : ∃ K, LipschitzWith K g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
    let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    IsViscositySolution (fun _ _ p => p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ E ℝ)))
        (univ ×ˢ Ioi 0) u ∧
      ∀ x : E, Tendsto u (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x)) := by
  intro L u
  obtain ⟨K, hg⟩ := hgLip
  have hH : Continuous H := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hdual (p : E →L[ℝ] ℝ) (v : E) : p v - H p ≤ L v := le_ciSup (dual_bddAbove hH hsuper v) p
  have hL : ConvexOn ℝ univ L := convex_lagrangian hdual
  have hub := value_le hdual hgb
  obtain ⟨hu, hinit, hmin⟩ := value_regular hH hdual
    (continuousOn_univ.mp (hL.continuousOn isOpen_univ)) hg hub
  refine ⟨⟨⟨hu.upperSemicontinuousOn, ?_⟩, ⟨hu.lowerSemicontinuousOn, ?_⟩⟩, hinit⟩
  · rintro ⟨x, t⟩ ⟨-, ht⟩ φ hφ hmax
    let p := fderiv ℝ φ (x, t)
    let P := p.comp (ContinuousLinearMap.inl ℝ E ℝ)
    obtain ⟨v, hv⟩ := supporting_velocity hconv hH P
    change L v ≤ P v - H P at hv
    obtain ⟨hpath, hslope⟩ := backward_test x v ht ((hφ.differentiable one_ne_zero) _).hasFDerivAt
    have hs : p (0, 1) + P v ≤ L v := by
      apply le_of_tendsto hslope
      filter_upwards [self_mem_nhdsWithin, hpath.eventually hmax,
        hpath.eventually eventually_mem_nhdsWithin] with r hr htest hpos
      rw [div_le_iff_of_neg (show r < 0 from hr)]
      have hb := value_backward hL hub hmin x v ht hr hpos.2
      change u (x, t) + r * L v ≤ u (x + r • v, t + r) at hb
      linarith only [htest, hb]
    change p (0, 1) + H P ≤ 0
    linarith only [hs, hv]
  · rintro ⟨x, t⟩ ⟨-, ht⟩ φ hφ htest
    let p := fderiv ℝ φ (x, t)
    let P := p.comp (ContinuousLinearMap.inl ℝ E ℝ)
    obtain ⟨v, hv⟩ := hmin x ht
    obtain ⟨hpath, hslope⟩ := backward_test x v ht ((hφ.differentiable one_ne_zero) _).hasFDerivAt
    have hs : L v ≤ p (0, 1) + P v := by
      apply ge_of_tendsto hslope
      filter_upwards [self_mem_nhdsWithin, hpath.eventually htest,
        hpath.eventually eventually_mem_nhdsWithin] with r hr htouch hpos
      rw [le_div_iff_of_neg (show r < 0 from hr)]
      have hb := hub (x + r • v) (show 0 < t + r from hpos.2) v
      rw [show x + r • v - (t + r) • v = x - t • v by rw [add_smul]; abel] at hb
      change u (x + r • v, t + r) ≤ (t + r) * L v + g (x - t • v) at hb
      change u (x, t) = t * L v + g (x - t • v) at hv
      linarith only [htouch, hb, hv]
    change 0 ≤ p (0, 1) + H P
    linarith only [hs, hdual P v]

end

end MathlibExt.Analysis.ViscositySolutionWanted
