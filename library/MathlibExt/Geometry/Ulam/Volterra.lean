/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Kernel
public import MathlibExt.Geometry.HippocratesLunes
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Solving the two Volterra equations for the meridian

The unknowns are changes from the spherical solution. Besides the displacement, keep
the integral term of the differentiated equation as a state variable. Then the velocity
is obtained by inverting a two by two matrix at the current state, and the whole state
is given by an integral of its earlier values. Conjugation by an exponential makes this
last integral a contraction even for a large Lipschitz constant.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma weighted_bound {a u L C M : ℝ} (hau : a ≤ u) (hC : 0 ≤ C) (hL : 2 * C < L)
    (hM : 0 ≤ M) {f : ℝ → E} (hf : Continuous f)
    (hb : ∀ t ∈ Icc a u, ‖f t‖ ≤ C * (Real.exp (L * t) * M)) :
    ‖Real.exp (-(L * u)) • ∫ t in a..u, f t‖ ≤ M / 2 := by
  have hLp : 0 < L := by linarith
  have hi : Continuous (fun t => C * (Real.exp (L * t) * M)) := by fun_prop
  have h := (intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hau).trans
    (intervalIntegral.integral_mono_on hau (hf.norm.intervalIntegrable a u)
      (hi.intervalIntegrable a u) hb)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left Real.exp hLp.ne', integral_exp, smul_eq_mul] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  refine h.trans ?_
  have h1 := mul_nonneg (mul_nonneg hC hM) (Real.exp_pos (L * a)).le
  have h2 := mul_le_mul_of_nonneg_right hL.le (mul_nonneg (Real.exp_pos (L * u)).le hM)
  field_simp
  nlinarith

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A smooth finite-dimensional integral kernel `F (u,v,e,z)` vanishing for `e = 0, z = 0`
on the square `[a,1]²`, `0 ≤ a ≤ 1`, admits a continuous solution inside any prescribed
positive radius for all small real parameters `e`. -/
theorem small_history_solution {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {F : ℝ × ℝ × ℝ × E → E} (hF : ContDiff ℝ ∞ F)
    (hz : ∀ u ∈ Icc a 1, ∀ v ∈ Icc a 1, F (u, v, 0, 0) = 0)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ e : ℝ in 𝓝 0, ∃ Z : ℝ → E, Continuous Z ∧
      ∀ u ∈ Icc a 1, ‖Z u‖ ≤ r ∧ Z u = ∫ v in a..u, F (u, v, e, Z v) := by
  let I := Icc a 1
  let S := I ×ˢ (I ×ˢ closedBall (0 : ℝ × E) r)
  have hcv : Convex ℝ S := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  have hcp : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hF.contDiffOn.exists_lipschitzOnWith (by simp) hcv hcp
  let L : ℝ := 2 * C + 1
  have hL : 2 * (C : ℝ) < L := by unfold L; linarith
  have hLp : 0 < L := by unfold L; positivity
  let d := r / Real.exp L
  have hd : 0 < d := div_pos hr (Real.exp_pos _)
  have hscale {v : ℝ} (hv : v ∈ I) : d ≤ Real.exp (L * v) * d ∧ Real.exp (L * v) * d ≤ r := by
    constructor
    · exact le_mul_of_one_le_left hd.le (Real.one_le_exp (mul_nonneg hLp.le (ha.trans hv.1)))
    · calc
        _ ≤ Real.exp L * d := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right hLp.le hv.2)) hd.le
        _ = r := mul_div_cancel₀ _ (Real.exp_pos L).ne'
  filter_upwards [closedBall_mem_nhds (0 : ℝ) hd] with e he
  have he' : ‖e‖ ≤ d := by simpa [mem_closedBall] using he
  let B := closedBall (0 : C(↥I, E)) d
  let Z (f : ↥B) (v : ℝ) := Real.exp (L * v) • f.val (projIcc a 1 ha' v)
  have hZ (f : ↥B) : Continuous (Z f) := by unfold Z; fun_prop
  have hsize (f : ↥B) (v : ℝ) (_ : v ∈ I) : ‖Z f v‖ ≤ Real.exp (L * v) * d := by
    rw [show Z f v = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((f.val.norm_coe_le_norm _).trans
      (show ‖f.val‖ ≤ d from (dist_zero_right f.val) ▸ mem_closedBall.mp f.property))
        (Real.exp_pos _).le
  have hmem (f : ↥B) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) : (u, v, e, Z f v) ∈ S := by
    refine ⟨hu, hv, ?_⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact (max_le (he'.trans (hscale hv).1) (hsize f v hv)).trans (hscale hv).2
  let H (f : ↥B) (u v : ℝ) := F (u, v, e, Z f v)
  have hH (f : ↥B) : Continuous (H f).uncurry := by
    have h := hZ f
    have hc := hF.continuous
    unfold Function.uncurry H
    fun_prop
  let A (f : ↥B) (u : ℝ) := Real.exp (-(L * u)) • ∫ v in a..u, H f u v
  have hA (f : ↥B) : Continuous (A f) := by
    exact (by fun_prop : Continuous (fun u => Real.exp (-(L * u)))).smul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (hH f) continuous_id)
  let T (f : ↥B) : C(↥I, E) := ⟨fun u => A f u, (hA f).comp continuous_subtype_val⟩
  have hT (f : ↥B) : T f ∈ B := by
    rw [show B = closedBall (0 : C(↥I, E)) d from rfl, mem_closedBall, dist_zero_right,
      ContinuousMap.norm_le _ hd.le]
    intro u
    refine (weighted_bound u.property.1 C.coe_nonneg hL hd.le ((hH f).uncurry_left u.val) ?_).trans
      (half_le_self hd.le)
    intro v hv
    have hv' : v ∈ I := ⟨hv.1, hv.2.trans u.property.2⟩
    have hm : (u.val, v, (0 : ℝ), (0 : E)) ∈ S :=
      ⟨u.property, hv', mem_closedBall_self hr.le⟩
    have h := hC.dist_le_mul _ (hmem f u.property hv') _ hm
    rw [hz _ u.property _ hv', dist_zero_right, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq,
      dist_self, dist_self, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (max_le (by positivity) (max_le (by positivity)
      (max_le (he'.trans (hscale hv').1) (hsize f v hv')))) C.coe_nonneg)
  let Φ (f : ↥B) : ↥B := ⟨T f, hT f⟩
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    change dist (T f) (T g) ≤ _
    rw [ContinuousMap.dist_le (by positivity)]
    intro u
    change dist (A f u) (A g u) ≤ _
    unfold A
    rw [dist_eq_norm, ← smul_sub, ← intervalIntegral.integral_sub
      (((hH f).uncurry_left u.val).intervalIntegrable _ _)
      (((hH g).uncurry_left u.val).intervalIntegrable _ _)]
    push_cast
    rw [one_div, inv_mul_eq_div]
    apply weighted_bound u.property.1 C.coe_nonneg hL dist_nonneg
      (((hH f).uncurry_left u.val).sub ((hH g).uncurry_left u.val))
    intro v hv
    have hv' : v ∈ I := ⟨hv.1, hv.2.trans u.property.2⟩
    rw [Pi.sub_apply, ← dist_eq_norm]
    refine (hC.dist_le_mul _ (hmem f u.property hv') _ (hmem g u.property hv')).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
    simp only [Prod.dist_eq, dist_self]
    refine max_le (by positivity) (max_le (by positivity) (max_le (by positivity) ?_))
    unfold Z
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (ContinuousMap.dist_apply_le_dist (f := f.val) (g := g.val) _) (Real.exp_pos _).le
  let : Nonempty ↥B := ⟨⟨0, mem_closedBall_self hd.le⟩⟩
  let : IsClosed B := isClosed_closedBall
  let f := ContractingWith.fixedPoint Φ hΦ
  have hfix : Φ f = f := hΦ.fixedPoint_isFixedPt
  refine ⟨Z f, hZ f, fun u hu => ⟨(hsize f u hu).trans (hscale hu).2, ?_⟩⟩
  have heq : A f u = f.val ⟨u, hu⟩ := congrArg (fun y : ↥B => y.val ⟨u, hu⟩) hfix
  unfold Z
  rw [projIcc_of_mem ha' hu, ← heq]
  unfold A H
  rw [Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']

end Contraction

local notation "P" => ℝ × ℝ
local notation "State" => P × P
local notation "Kernel" => ℝ × ℝ × ℝ × P × P → P

/-- The columns of the diagonal kernel after subtracting its constant term in velocity. -/
def columns (K : Kernel) (u e : ℝ) (x : P) : State :=
  (K (u, u, e, x, (1, 0)) - K (u, u, e, x, 0), K (u, u, e, x, (0, 1)) - K (u, u, e, x, 0))

/-- On `[a,1]` the diagonal depends affinely on velocity with positive determinant
at zero displacement and zero parameter. -/
def RegularDiagonal (a : ℝ) (K : Kernel) : Prop :=
  ∀ u ∈ Icc a 1, 0 < det2 (columns K u 0 0).1 (columns K u 0 0).2 ∧
    ∀ (e : ℝ) (x v : P), K (u, u, e, x, v) = K (u, u, e, x, 0) +
      v.1 • (columns K u e x).1 + v.2 • (columns K u e x).2

/-- Above a positive threshold the identity has a smooth, everywhere positive extension. -/
lemma smooth_pos_extension {b : ℝ} (hb : 0 < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧ ∀ x ≥ b, f x = x := by
  let w (x : ℝ) := Real.smoothTransition (x / b)
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => x / b))
  refine ⟨fun x => (1 - w x) * b + w x * x, by fun_prop, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ≤ 0
    · simp [w, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hb.le), hb]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) hb.le)
        (mul_pos (Real.smoothTransition.pos_of_pos (div_pos (not_le.mp hx) hb)) (not_le.mp hx))
  · simp [w, Real.smoothTransition.one_of_one_le ((one_le_div hb).mpr hx)]

private lemma cramer {p q : P} (h : 0 < det2 p q) (y : P) :
    (det2 y q / det2 p q) • p + (det2 p y / det2 p q) • q = y := by
  have hn := h.ne'
  unfold det2 at *
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hn] <;> ring

private lemma solve_diagonal {a : ℝ} (ha : a ≤ 1) {K : Kernel} (hK : ContDiff ℝ ∞ K)
    (hd : RegularDiagonal a K) {R : ℝ × ℝ → P} (hR : ContDiff ℝ ∞ R)
    (n : ℕ) : ∃ V : ℝ × ℝ × State → P, ContDiff ℝ ∞ V ∧
      (∀ u e, R (u, e) = 0 → K (u, u, e, 0, 0) = 0 → V (u, e, 0) = 0) ∧
      ∀ᶠ p : ℝ × State in 𝓝 0, ∀ u ∈ Icc a 1,
        (n.factorial : ℝ) • K (u, u, p.1, p.2.1, V (u, p)) + p.2.2 = R (u, p.1) := by
  let A (z : ℝ × ℝ × State) := columns K z.1 z.2.1 z.2.2.1
  let D (z : ℝ × ℝ × State) := det2 (A z).1 (A z).2
  have hA : ContDiff ℝ ∞ A := by unfold A columns; fun_prop
  have hD : ContDiff ℝ ∞ D := by unfold D det2; fun_prop
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha)
    (show ContinuousOn (fun t => D (t, 0)) (Icc a 1) from
      (hD.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have ht' : 0 < D (t, 0) := (hd t ht).1
  let b := D (t, 0) / 2
  have hb : 0 < b := half_pos ht'
  obtain ⟨f, hf, hfpos, hfid⟩ := smooth_pos_extension hb
  have hdet : ∀ᶠ p : ℝ × State in 𝓝 0, ∀ u ∈ Icc a 1, b < D (u, p) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    exact (hD.continuous.comp continuous_swap).continuousAt.eventually
      (lt_mem_nhds ((half_lt_self ht').trans_le (hmin hu)))
  let Y (z : ℝ × ℝ × State) := (n.factorial : ℝ)⁻¹ • (R (z.1, z.2.1) - z.2.2.2) -
    K (z.1, z.1, z.2.1, z.2.2.1, 0)
  have hY : ContDiff ℝ ∞ Y := by unfold Y; fun_prop
  let V (z : ℝ × ℝ × State) : P :=
    (det2 (Y z) (A z).2 / f (D z), det2 (A z).1 (Y z) / f (D z))
  refine ⟨V, ?_, ?_, ?_⟩
  · unfold V det2
    fun_prop (disch := intro x; exact (hfpos _).ne')
  · intro u e hR0 hz
    have he : Y (u, e, 0) = 0 := by
      change (n.factorial : ℝ)⁻¹ • (R (u, e) - 0) - K (u, u, e, 0, 0) = 0
      simp [hR0, hz]
    simp [V, he, det2]
  filter_upwards [hdet] with p hp u hu
  have hd' := hp u hu
  have hsol : (V (u, p)).1 • (A (u, p)).1 + (V (u, p)).2 • (A (u, p)).2 = Y (u, p) := by
    simp only [V, hfid _ hd'.le]
    exact cramer (hb.trans hd') _
  rw [(hd u hu).2, add_assoc]
  change (n.factorial : ℝ) • (K (u, u, p.1, p.2.1, 0) +
    ((V (u, p)).1 • (A (u, p)).1 + (V (u, p)).2 • (A (u, p)).2)) + p.2.2 = _
  rw [hsol]
  unfold Y
  rw [add_sub_cancel, smul_inv_smul₀ (by positivity : (n.factorial : ℝ) ≠ 0), sub_add_cancel]

private lemma zero_partial {K : Kernel} (hK : ContDiff ℝ ∞ K) {e v : ℝ} {I : Set ℝ}
    (ho : IsOpen I) (hz : ∀ u ∈ I, K (u, v, e, 0, 0) = 0) (n : ℕ) (u : ℝ) (hu : u ∈ I) :
    cutDeriv (regularPart n K) (u, v, e, 0, 0) = 0 := by
  have aux {J : Kernel} (hj : ContDiff ℝ ∞ J) (hj0 : ∀ t ∈ I, J (t, v, e, 0, 0) = 0)
      (s : ℝ) (hs : s ∈ I) : cutDeriv J (s, v, e, 0, 0) = 0 := by
    apply (hasDerivAt_cut hj s v (e, 0, 0)).unique
    exact (hasDerivAt_const s (0 : P)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ho.mem_nhds hs) hj0)
  induction n generalizing K with
  | zero => exact aux hK hz u hu
  | succ n ih =>
    rw [regularPart]
    exact ih (smooth_lowerOrder n hK) (by intro s hs; simp [lowerOrder, hz s hs, aux hK hz s hs])

private lemma recover_history {a : ℝ} (n : ℕ) {K : Kernel} (hK : ContDiff ℝ ∞ K)
    {Y : ℝ → ℝ × P × P} (hY : Continuous Y) {g : ℝ → P} (hg : ContDiff ℝ ∞ g)
    (hg0 : g =ᶠ[𝓝 a] 0)
    (he : ∀ u ∈ Icc a 1, iteratedDeriv (n + 1) (history a n K Y) u = iteratedDeriv (n + 1) g u) :
    ∀ u ∈ Icc a 1, history a n K Y u = g u := by
  induction n using Nat.strong_induction_on generalizing K g
  rename_i n ih
  have hdiff : Differentiable ℝ (history a n K Y) := by
    intro u
    cases n with
    | zero =>
      have hc := hK.continuous
      have hc' := (smooth_cutDeriv hK).continuous
      have h := hasDerivAt_history (F := fun t v => K (t, v, Y v))
        (D := fun t v => cutDeriv K (t, v, Y v))
        (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
        (fun t v => hasDerivAt_cut hK t v (Y v)) a u
      unfold history
      simpa using h.differentiableAt
    | succ n => exact (hasDerivAt_history_succ a n hK hY u).differentiableAt
  have hd : ∀ u ∈ Icc a 1, deriv (history a n K Y) u = deriv g u := by
    cases n with
    | zero => simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using he
    | succ n =>
      have hk := smooth_lowerOrder n hK
      have h1 : deriv (history a (n + 1) K Y) = history a n (lowerOrder n K) Y :=
        funext fun t => (hasDerivAt_history_succ a n hK hY t).deriv
      rw [h1]
      have h2 : deriv g =ᶠ[𝓝 a] 0 := by simpa using hg0.deriv
      have h3 := (contDiff_infty_iff_deriv.mp hg).2
      simp only [iteratedDeriv_succ' (n := n + 1), h1] at he
      exact ih n (Nat.lt_succ_self n) hk h3 h2 he
  refine eq_of_has_deriv_right_eq (f' := deriv g) ?_ ?_ hdiff.continuous.continuousOn
    hg.continuous.continuousOn ?_
  · intro u hu
    rw [← hd u (mem_Icc_of_Ico hu)]
    exact (hdiff u).hasDerivAt.hasDerivWithinAt
  · exact fun u _ => (hg.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
  · simp [history, hg0.self_of_nhds]

private lemma smooth_rhs (n : ℕ) {G : ℝ × ℝ → P} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => iteratedDeriv n (fun t => G (t, z.2)) z.1) := by
  induction n with
  | zero => simpa using hG
  | succ n ih =>
    let H (z : ℝ × ℝ) := iteratedDeriv n (fun t => G (t, z.2)) z.1
    have hH : ContDiff ℝ ∞ H := ih
    have he : (fun z : ℝ × ℝ => iteratedDeriv (n + 1) (fun t => G (t, z.2)) z.1) =
        fun z => fderiv ℝ H z (1, 0) := by
      funext z
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun u => H (u, z.2)) (fderiv ℝ H (z.1, z.2) (1, 0)) z.1 :=
        (hH.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.1
          (f := fun u : ℝ => (u, z.2)) (f' := (1, 0))
          (HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2))
      exact hd.deriv
    rw [he]
    exact (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma state_deriv {F : ℝ × ℝ × ℝ × State → State} (hF : ContDiff ℝ ∞ F)
    {Z : ℝ → State} (hZ : Continuous Z) (a e u : ℝ) :
    HasDerivAt (fun t => ∫ v in a..t, F (t, v, e, Z v))
      (F (u, u, e, Z u) + ∫ v in a..u, cutDeriv F (u, v, e, Z v)) u := by
  have h := hF.continuous
  have h' := (smooth_cutDeriv hF).continuous
  exact hasDerivAt_history (F := fun t v => F (t, v, e, Z v))
    (D := fun t v => cutDeriv F (t, v, e, Z v))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun t v => hasDerivAt_cut hF t v (e, Z v)) a u

private lemma smooth_state {a e : ℝ} {F : ℝ × ℝ × ℝ × State → State} (hF : ContDiff ℝ ∞ F)
    {Z : ℝ → State} (hZ : Continuous Z)
    (he : ∀ u ∈ Icc a 1, Z u = ∫ v in a..u, F (u, v, e, Z v)) :
    ContDiffOn ℝ ∞ Z (Ioo a 1) := by
  have aux (n : ℕ) : ContDiffOn ℝ n Z (Ioo a 1) ∧
      ∀ J : ℝ × ℝ × ℝ × State → State, ContDiff ℝ ∞ J →
        ContDiffOn ℝ n (fun t => ∫ v in a..t, J (t, v, e, Z v)) (Ioo a 1) := by
    induction n with
    | zero =>
      refine ⟨by simpa using hZ.continuousOn, fun J hJ => ?_⟩
      have hj := hJ.continuous
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun t v => J (t, v, e, Z v)) (by unfold Function.uncurry; fun_prop)
        continuous_id).continuousOn
    | succ n ih =>
      suffices h : ∀ J : ℝ × ℝ × ℝ × State → State, ContDiff ℝ ∞ J →
          ContDiffOn ℝ (n + 1 : ℕ) (fun t => ∫ v in a..t, J (t, v, e, Z v)) (Ioo a 1) from
        ⟨(h F hF).congr fun t ht => he t (Ioo_subset_Icc_self ht), h⟩
      intro J hJ
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun u _ => (state_deriv hJ hZ a e u).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have hd : ContDiffOn ℝ n (fun t => J (t, t, e, Z t)) (Ioo a 1) :=
        (contDiff_infty.mp hJ n).comp_contDiffOn (f := fun t => (t, t, e, Z t))
          (contDiffOn_id.prodMk (contDiffOn_id.prodMk (contDiffOn_const.prodMk ih.1)))
      exact (hd.add (ih.2 _ (smooth_cutDeriv hJ))).congr fun u _ => (state_deriv hJ hZ a e u).deriv
  exact contDiffOn_infty.mpr fun n => (aux n).1

private lemma small_state_deriv {a : ℝ} (ha : 0 ≤ a)
    {F : ℝ × ℝ × ℝ × State → State} (hF : ContDiff ℝ ∞ F)
    (hF0 : ∀ u v : ℝ, F (u, v, 0, 0) = 0)
    {V : ℝ × ℝ × State → P} (hV : ContDiff ℝ ∞ V) (hV0 : ∀ u, V (u, 0, 0) = 0)
    {r : ℝ} (hr : 0 < r) : ∃ d : ℝ, 0 < d ∧ ∀ (e : ℝ) (Z : ℝ → State), Continuous Z →
      (∀ u ∈ Icc a 1, ‖(e, Z u)‖ ≤ d) → (∀ u ∈ Icc a 1, Z u = ∫ v in a..u, F (u, v, e, Z v)) →
      ∀ u ∈ Ioo a 1, ‖deriv (fun t => V (t, e, Z t)) u‖ ≤ r := by
  let D (u : ℝ) (p : (ℝ × State) × State) := fderiv ℝ V (u, p.1) (1, 0, p.2)
  have hD0 (u : ℝ) : D u 0 = 0 := by
    have hd := (hV.differentiable (by simp) (u, 0, 0)).hasFDerivAt.comp_hasDerivAt u
      (f := fun t : ℝ => (t, (0 : ℝ), (0 : State))) (f' := (1, 0, 0))
      (HasDerivAt.prodMk (hasDerivAt_id' u) (hasDerivAt_const u ((0 : ℝ), (0 : State))))
    simp only [Function.comp_def, hV0] at hd
    exact hd.unique (hasDerivAt_const u 0)
  have hD : ∀ᶠ p in 𝓝 (0 : (ℝ × State) × State), ∀ u ∈ Icc a 1, ‖D u p‖ < r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u _
    have hd : Continuous (fun z : ((ℝ × State) × State) × ℝ => ‖D z.2 z.1‖) := by
      have h := hV.continuous_fderiv (by simp)
      unfold D
      fun_prop
    exact hd.continuousAt.eventually (gt_mem_nhds (by simpa [hD0] using hr))
  obtain ⟨δ, hδ, hδb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  have hz (u v : ℝ) : cutDeriv F (u, v, 0, 0) = 0 := by
    have h := hasDerivAt_cut hF u v (0, 0)
    simp only [hF0] at h
    exact h.unique (hasDerivAt_const u 0)
  have hsmall : ∀ᶠ p : ℝ × State in 𝓝 0, ∀ q ∈ Icc a 1 ×ˢ Icc a 1,
      ‖F (q.1, q.2, p)‖ < δ / 2 ∧ ‖cutDeriv F (q.1, q.2, p)‖ < δ / 2 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q _
    have hm : Continuous (fun z : (ℝ × State) × P => (z.2.1, z.2.2, z.1)) := by fun_prop
    have hf := (hF.continuous.comp hm).norm
    have hg := ((smooth_cutDeriv hF).continuous.comp hm).norm
    refine (hf.continuousAt.eventually (gt_mem_nhds ?_)).and
      (hg.continuousAt.eventually (gt_mem_nhds ?_))
    · change ‖F (q.1, q.2, 0, 0)‖ < δ / 2
      rw [hF0, norm_zero]; exact half_pos hδ
    · change ‖cutDeriv F (q.1, q.2, 0, 0)‖ < δ / 2
      rw [hz, norm_zero]; exact half_pos hδ
  obtain ⟨d, hd, hdb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hsmall
  refine ⟨min d δ, lt_min hd hδ, ?_⟩
  intro e Z hZ hsize he u hu
  have hu' := Ioo_subset_Icc_self hu
  have hbound (v : ℝ) (hv : v ∈ Icc a 1) := hdb (show (e, Z v) ∈ closedBall 0 d by
    rw [mem_closedBall, dist_zero_right]; exact (hsize v hv).trans (min_le_left _ _))
    (u, v) ⟨hu', hv⟩
  let z' := F (u, u, e, Z u) + ∫ v in a..u, cutDeriv F (u, v, e, Z v)
  have hder : HasDerivAt Z z' u := (state_deriv hF hZ a e u).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun t ht => he t (Ioo_subset_Icc_self ht))
  have hb : ‖z'‖ ≤ δ := by
    have h1 : ‖∫ v in a..u, cutDeriv F (u, v, e, Z v)‖ ≤ δ / 2 * |u - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      have h := uIoc_subset_uIcc hv
      rw [uIcc_of_le hu.1.le] at h
      exact (hbound v (Icc_subset_Icc_right hu.2.le h)).2.le
    have h2 := mul_le_of_le_one_right (half_pos hδ).le
      (show |u - a| ≤ 1 by rw [abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])
    exact (norm_add_le _ _).trans ((add_le_add (hbound u hu').1.le (h1.trans h2)).trans
      (add_halves δ).le)
  have hdV := (hV.differentiable (by simp) (u, e, Z u)).hasFDerivAt.comp_hasDerivAt u
    (f := fun t : ℝ => (t, e, Z t)) (f' := (1, 0, z'))
    (HasDerivAt.prodMk (hasDerivAt_id' u) (HasDerivAt.prodMk (hasDerivAt_const u e) hder))
  have hm : ((e, Z u), z') ∈ closedBall (0 : (ℝ × State) × State) δ := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact max_le ((hsize u hu').trans (min_le_right _ _)) hb
  exact hdV.deriv.symm ▸ (hδb hm u hu').le

private lemma state_zero_left {a b e : ℝ} (hab : a < b) (ha : a < 1)
    {F : ℝ × ℝ × ℝ × State → State} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ u < b, ∀ v < b, F (u, v, e, 0) = 0)
    {Z : ℝ → State} (hZ : Continuous Z)
    (he : ∀ u ∈ Icc a 1, Z u = ∫ v in a..u, F (u, v, e, Z v)) :
    ∃ t ∈ Ioo a b, ∀ u ∈ Icc a t, Z u = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hZ.continuousOn (s := Icc a 1))
  have hM0 := (norm_nonneg _).trans (hM a ⟨le_rfl, ha.le⟩)
  let S := Icc a 1 ×ˢ (Icc a 1 ×ˢ ({e} ×ˢ closedBall (0 : State) M))
  have hcv : Convex ℝ S := (convex_Icc _ _).prod
    ((convex_Icc _ _).prod ((convex_singleton _).prod (convex_closedBall _ _)))
  have hcp : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_singleton.prod (isCompact_closedBall _ _)))
  obtain ⟨C, hC⟩ := hF.contDiffOn.exists_lipschitzOnWith (by simp) hcv hcp
  obtain ⟨t, hat, ht⟩ := exists_between (lt_min (lt_min hab ha)
    (lt_add_of_pos_right a (by positivity : 0 < 1 / ((C : ℝ) + 1))))
  obtain ⟨ht', htC⟩ := lt_min_iff.mp ht
  obtain ⟨htb, ht1⟩ := lt_min_iff.mp ht'
  obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hat.le)
    hZ.norm.continuousOn
  have hw' : w ∈ Icc a 1 := ⟨hw.1, hw.2.trans ht1.le⟩
  have hbound : ‖Z w‖ ≤ C * ‖Z w‖ * |w - a| := by
    conv_lhs => rw [he w hw']
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    have hv' := uIoc_subset_uIcc hv
    rw [uIcc_of_le hw.1] at hv'
    have hvt := Icc_subset_Icc_right hw.2 hv'
    have hv1 := Icc_subset_Icc_right ht1.le hvt
    have hm : (w, v, e, Z v) ∈ S :=
      ⟨hw', hv1, rfl, by rw [mem_closedBall, dist_zero_right]; exact hM v hv1⟩
    have hm0 : (w, v, e, (0 : State)) ∈ S := ⟨hw', hv1, rfl, mem_closedBall_self hM0⟩
    have h := hC.dist_le_mul _ hm _ hm0
    rw [h0 w (hw.2.trans_lt htb) v (hvt.2.trans_lt htb), dist_zero_right] at h
    simp only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hmax hvt) C.coe_nonneg)
  have hlt : (C : ℝ) * |w - a| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).mp
      (show w - a < 1 / ((C : ℝ) + 1) by linarith [hw.2])
    nlinarith [hw.1]
  have hzero : ‖Z w‖ ≤ 0 := by
    by_contra! hp
    nlinarith [mul_lt_mul_of_pos_right hlt hp]
  exact ⟨t, ⟨hat, htb⟩, fun u hu => norm_le_zero_iff.mp ((hmax hu).trans hzero)⟩

/-- Smooth velocity on the open parameter interval with derivative bounded by `r`, and
zero change in both position and velocity on a nontrivial initial interval. -/
structure Controlled (a r : ℝ) (X V : ℝ → P) : Prop where
  smooth : ContDiffOn ℝ ∞ V (Ioo a 1)
  bound : ∀ u ∈ Ioo a 1, ‖deriv V u‖ ≤ r
  initial : ∃ t > a, ∀ u ∈ Icc a t, X u = 0 ∧ V u = 0

/-- For `0 ≤ a < 1`, solve both first-kind equations of integer order `n` jointly.
The smooth kernel vanishes at the reference state, and its diagonal is affine in velocity
with positive determinant at the reference state on `[a,1]`. The smooth forcing vanishes
at parameter zero. For all parameters, the forcing and zero-state kernel vanish below
`b > a`. For all small parameters there is a continuous velocity and its primitive,
both zero initially and bounded by `r > 0` on `[a,1]`, with smooth velocity and derivative
bounded by `r` on `(a,1)`. -/
theorem exists_moment_history {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hab : a < b) (n : ℕ)
    {K : Kernel} (hK : ContDiff ℝ ∞ K) (hd : RegularDiagonal a K)
    (hz : ∀ u v : ℝ, K (u, v, 0, 0, 0) = 0)
    (hKb : ∀ u < b, ∀ v < b, ∀ e, K (u, v, e, 0, 0) = 0)
    {G : ℝ × ℝ → P} (hG : ContDiff ℝ ∞ G) (hG0 : ∀ u, G (u, 0) = 0)
    (hGb : ∀ t < b, ∀ e, G (t, e) = 0)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ e : ℝ in 𝓝 0, ∃ X V : ℝ → P, Continuous X ∧ Continuous V ∧
      Controlled a r X V ∧
      ∀ u ∈ Icc a 1, ‖X u‖ ≤ r ∧ ‖V u‖ ≤ r ∧ X u = (∫ v in a..u, V v) ∧
        history a n K (fun v => (e, X v, V v)) u = G (u, e) := by
  let R (z : ℝ × ℝ) := iteratedDeriv (n + 1) (fun t => G (t, z.2)) z.1
  have hR : ContDiff ℝ ∞ R := smooth_rhs _ hG
  have hGa (u : ℝ) (hu : u < b) (e : ℝ) : (fun t => G (t, e)) =ᶠ[𝓝 u] 0 :=
    Filter.eventually_of_mem (gt_mem_nhds hu) fun t ht => hGb t ht e
  obtain ⟨V, hV, hVz, hsolve⟩ := solve_diagonal ha'.le hK hd hR n
  have hV0 (u : ℝ) : V (u, 0, 0) = 0 := hVz u 0 (by simp [R, hG0]) (hz u u)
  have hVb (u : ℝ) (hu : u < b) (e : ℝ) : V (u, e, 0) = 0 := by
    apply hVz u e _ (hKb u hu u hu e)
    exact ((hGa u hu e).iteratedDeriv_eq (n + 1)).trans (by simp)
  let L := cutDeriv (regularPart n K)
  have hL : ContDiff ℝ ∞ L := smooth_cutDeriv (smooth_regularPart n hK)
  let F (p : ℝ × ℝ × ℝ × State) : State :=
    (V p.2, L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, V p.2))
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hF0 (u v : ℝ) : F (u, v, 0, 0) = 0 := by
    change (V (v, 0, 0), cutDeriv (regularPart n K) (u, v, 0, 0, V (v, 0, 0))) = 0
    rw [hV0 v, zero_partial hK isOpen_univ (fun t _ => hz t v) n u (mem_univ _)]
    rfl
  have hFb (e u : ℝ) (hu : u < b) (v : ℝ) (hv : v < b) : F (u, v, e, 0) = 0 := by
    change (V (v, e, 0), cutDeriv (regularPart n K) (u, v, e, 0, V (v, e, 0))) = 0
    rw [hVb v hv e, zero_partial hK (isOpen_Iio (a := b)) (fun t ht => hKb t ht v hv e) n u hu]
    rfl
  obtain ⟨s, hs0, hsbound⟩ := small_state_deriv ha hF hF0 hV hV0 hr
  have hsmall : ∀ᶠ p : ℝ × State in 𝓝 0, ∀ u ∈ Icc a 1, ‖V (u, p)‖ < r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    exact (hV.continuous.comp continuous_swap).norm.continuousAt.eventually
      (gt_mem_nhds (by change ‖V (u, 0, 0)‖ < r; rw [hV0 u, norm_zero]; exact hr))
  obtain ⟨d, hd0, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hsolve.and hsmall)
  have hsmall' := small_history_solution ha ha'.le hF (fun u _ v _ => hF0 u v)
    (lt_min (lt_min hd0 hs0) hr)
  filter_upwards [hsmall', closedBall_mem_nhds (0 : ℝ) (lt_min hd0 hs0)] with e he he'
  obtain ⟨Z, hZ, hZeq⟩ := he
  let X (v : ℝ) := (Z v).1
  let W (v : ℝ) := V (v, e, Z v)
  have hX : Continuous X := hZ.fst
  have hW : Continuous W := hV.continuous.comp (by fun_prop :
    Continuous (fun v : ℝ => (v, e, Z v)))
  have hsz (u : ℝ) (hu : u ∈ Icc a 1) : ‖(e, Z u)‖ ≤ min d s := by
    rw [Prod.norm_mk]
    exact max_le (by simpa [mem_closedBall] using he') ((hZeq u hu).1.trans (min_le_left _ _))
  have hs (u : ℝ) (hu : u ∈ Icc a 1) := hball (show (e, Z u) ∈ closedBall 0 d by
    rw [mem_closedBall, dist_zero_right]; exact (hsz u hu).trans (min_le_left _ _))
  have hctl : Controlled a r X W := by
    have hsol (u : ℝ) (hu : u ∈ Icc a 1) := (hZeq u hu).2
    refine ⟨hV.comp_contDiffOn (contDiffOn_id.prodMk (contDiffOn_const.prodMk
      (smooth_state hF hZ hsol))), hsbound e Z hZ
        (fun u hu => (hsz u hu).trans (min_le_right _ _)) hsol, ?_⟩
    obtain ⟨t, ht, htz⟩ := state_zero_left hab ha' hF (hFb e) hZ hsol
    refine ⟨t, ht.1, fun u hu => ?_⟩
    unfold X W
    rw [htz u hu, hVb u (hu.2.trans_lt ht.2) e]
    exact ⟨rfl, rfl⟩
  have hi (u : ℝ) : IntervalIntegrable (fun v => F (u, v, e, Z v)) volume a u :=
    (hF.continuous.comp (by fun_prop : Continuous (fun v => (u, v, e, Z v)))).intervalIntegrable _ _
  have hY : Continuous (fun v => (e, X v, W v)) := by fun_prop
  have hG' : ContDiff ℝ ∞ (fun t => G (t, e)) := by fun_prop
  have heq := recover_history (a := a) n hK hY hG' (hGa a hab e) (by
    intro u hu
    rw [iteratedDeriv_history a n hK hY u]
    have hj : (∫ v in a..u, L (u, v, e, X v, W v)) = (Z u).2 := by
      exact ((ContinuousLinearMap.snd ℝ P P).intervalIntegral_comp_comm (hi u)).trans
        (congrArg Prod.snd (hZeq u hu).2.symm)
    rw [show (∫ v in a..u, cutDeriv (regularPart n K) (u, v, e, X v, W v)) = (Z u).2 from hj]
    exact (hs u hu).1 u hu)
  refine ⟨X, W, hX, hW, hctl, fun u hu => ⟨(norm_fst_le (Z u)).trans
    ((hZeq u hu).1.trans (min_le_right _ _)), ((hs u hu).2 u hu).le, ?_, heq u hu⟩⟩
  exact (congrArg Prod.fst (hZeq u hu).2).trans
    ((ContinuousLinearMap.fst ℝ P P).intervalIntegral_comp_comm (hi u)).symm

end MathlibExt.Geometry.UlamWanted.Ulam
