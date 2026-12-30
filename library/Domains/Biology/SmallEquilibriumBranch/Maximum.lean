/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SmallEquilibriumBranch.Classical
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import MathlibExt.Analysis.PDE.HeatKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison for the stationary fields

At a positive interior maximum a positive reaction coefficient gives an upper bound.
For strict positivity use a translated heat kernel as a barrier: at a sufficiently small
time its Laplacian dominates bounded first and zeroth order terms away from the center.
-/

open Filter Set Metric InnerProductSpace
open scoped Topology RealInnerProductSpace Laplacian ContDiff
open MathlibExt.Analysis.PDE.HeatKernel MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open WantedExt.Biology.SmallTumourEquilibriumWanted renaming fluxDivergence → divergence

noncomputable section
namespace SmallEquilibriumBranch.Comparison

variable {d : ℕ} {Ω : Set (E d)} {D q u v : E d → ℝ} {B : E d → E d} {x z : E d} {a M r : ℝ}

/-- The scalar stationary operator after expanding both fluxes. -/
@[expose] public def op (D : E d → ℝ) (B : E d → E d) (q u : E d → ℝ) (x : E d) : ℝ :=
  q x * u x - fderiv ℝ u x (B x) - D x * Δ u x

/-- A scalar times a vector field satisfies the divergence product rule at differentiability
points of the factors. -/
public theorem divergence_smul (hu : DifferentiableAt ℝ u x) (hB : DifferentiableAt ℝ B x) :
    divergence (fun y => u y • B y) x = u x * divergence B x + fderiv ℝ u x (B x) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he := congrArg (fderiv ℝ u x) (e.sum_repr' (B x))
  simp only [map_sum, map_smul, smul_eq_mul, e, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul] at he
  unfold divergence
  rw [fderiv_fun_smul hu hB, ← he, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

/-- The divergence of the gradient is the trace of the Hessian at a `C²` point. -/
public theorem divergence_gradient (hu : ContDiffAt ℝ 2 u x) :
    divergence (gradient u) x = Δ u x := by
  let T := (InnerProductSpace.toDual ℝ (E d)).symm.toContinuousLinearEquiv
  have hh := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : fderiv ℝ (gradient u) x = T.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ u) x) :=
    (T.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  rw [divergence, hd, laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  simp only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply]
  have h (f : E d →L[ℝ] ℝ) : T f i = f (EuclideanSpace.single i 1) := by
    have h' := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := f)
      (x := EuclideanSpace.single i 1)
    rw [EuclideanSpace.inner_single_right, one_mul] at h'
    exact h'
  exact h _

/-- The operator commutes with taking a difference of `C²` fields. -/
public lemma op_sub (D : E d → ℝ) (B : E d → E d) (q : E d → ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    op D B q (u - v) x = op D B q u x - op D B q v x := by
  unfold op
  rw [hu.laplacian_sub hv, fderiv_sub (hu.differentiableAt (by norm_num))
    (hv.differentiableAt (by norm_num)), sub_apply, Pi.sub_apply]
  ring

private lemma op_smul (D : E d → ℝ) (B : E d → E d) (q : E d → ℝ)
    (hu : ContDiffAt ℝ 2 u x) (t : ℝ) : op D B q (t • u) x = t * op D B q u x := by
  unfold op
  rw [laplacian_smul _ hu, fderiv_const_smul (hu.differentiableAt (by norm_num))]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

private lemma at_max (hD : 0 ≤ D x) (hu : ContDiffAt ℝ 2 u x) (hx : IsLocalMax u x) :
    q x * u x ≤ op D B q u x := by
  have hΔ := laplacian_nonpos_of_isLocalMax hu hx
  rw [op, hx.fderiv_eq_zero, zero_apply, sub_zero]
  linarith [mul_nonpos_of_nonneg_of_nonpos hD hΔ]

/-- A `C²` subsolution on the closure of a bounded open set, with zero boundary values,
nonnegative diffusion and reaction bounded below by `a > 0` inside, satisfies `a u ≤ M` on the
closure if the load is bounded above by `M ≥ 0` inside. No sign condition on the drift is needed. -/
public lemma upper (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (ha : 0 < a) (hM : 0 ≤ M)
    (hD : ∀ x ∈ Ω, 0 ≤ D x) (hq : ∀ x ∈ Ω, a ≤ q x) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : ∀ x ∈ frontier Ω, u x = 0) (he : ∀ x ∈ Ω, op D B q u x ≤ M) :
    ∀ x ∈ closure Ω, a * u x ≤ M := by
  intro x hx
  obtain ⟨z, hzc, hm⟩ := hc.exists_isMaxOn ⟨_, hx⟩ hu.continuousOn
  apply (mul_le_mul_of_nonneg_left (hm hx) ha.le).trans
  by_cases h : u z ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.le h).trans hM
  have hzo : z ∈ Ω := by
    by_contra hn
    exact h (hz z ⟨hzc, by rwa [ho.interior_eq]⟩).le
  have hn := mem_of_superset (ho.mem_nhds hzo) subset_closure
  exact (mul_le_mul_of_nonneg_right (hq z hzo) (le_of_not_ge h)).trans
    ((at_max (hD z hzo) (hu.contDiffAt hn) (hm.isLocalMax hn)).trans (he z hzo))

private lemma lower (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (ha : 0 < a) (hM : 0 ≤ M)
    (hD : ∀ x ∈ Ω, 0 ≤ D x) (hq : ∀ x ∈ Ω, a ≤ q x) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : ∀ x ∈ frontier Ω, u x = 0) (he : ∀ x ∈ Ω, -M ≤ op D B q u x) :
    ∀ x ∈ closure Ω, -M ≤ a * u x := by
  have he' (x) (hx : x ∈ Ω) : op D B q ((-1 : ℝ) • u) x ≤ M := by
    rw [op_smul _ _ _ (hu.contDiffAt (mem_of_superset (ho.mem_nhds hx) subset_closure))]
    linarith [he x hx]
  have h := upper ho hc ha hM hD hq (hu.const_smul (-1 : ℝ))
    (fun x hx => by simp [hz x hx]) he'
  intro x hx
  have h' := h x hx
  simp only [smul_eq_mul, neg_one_mul, mul_neg] at h'
  linarith

/-- For a `C²` field on the closure of a bounded open set with zero boundary values, suppose
the diffusion is nonnegative and the reaction at least `a > 0` inside. An absolute load bound
`M ≥ 0` inside gives the absolute value bound `M / a` on the closure. -/
public lemma bound (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (ha : 0 < a) (hM : 0 ≤ M)
    (hD : ∀ x ∈ Ω, 0 ≤ D x) (hq : ∀ x ∈ Ω, a ≤ q x) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : ∀ x ∈ frontier Ω, u x = 0) (he : ∀ x ∈ Ω, |op D B q u x| ≤ M) :
    ∀ x ∈ closure Ω, a * |u x| ≤ M := by
  intro x hx
  rw [← abs_of_pos ha, ← abs_mul, abs_le]
  exact ⟨lower ho hc ha hM hD hq hu hz (fun y hy => (abs_le.mp (he y hy)).1) x hx,
    upper ho hc ha hM hD hq hu hz (fun y hy => (abs_le.mp (he y hy)).2) x hx⟩

/-- A supersolution on a bounded open set, `C²` up to its boundary with zero trace, is
nonnegative on the closure if the diffusion is nonnegative and the reaction has a uniform
positive lower bound inside. -/
public lemma nonnegative (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (ha : 0 < a)
    (hD : ∀ x ∈ Ω, 0 ≤ D x) (hq : ∀ x ∈ Ω, a ≤ q x) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hz : ∀ x ∈ frontier Ω, u x = 0) (he : ∀ x ∈ Ω, 0 ≤ op D B q u x) :
    ∀ x ∈ closure Ω, 0 ≤ u x := by
  intro x hx
  have h := lower ho hc ha le_rfl hD hq hu hz (by simpa using he) x hx
  rw [neg_zero] at h
  exact nonneg_of_mul_nonneg_right h ha

private def bump (K : ℝ) (z x : E d) := heatKernel (E d) (1 / (2 * K)) (x - z)

private lemma bump_props (z : E d) {K : ℝ} (hK : 0 < K) :
    ContDiff ℝ 2 (bump K z) ∧ (∀ x, 0 < bump K z x) ∧
      ∀ x y, bump K z x ≤ bump K z y ↔ dist y z ≤ dist x z := by
  let t := 1 / (2 * K)
  have ht : 0 < t := by unfold t; positivity
  have hq : ContDiff ℝ 2 (fun x : E d => ‖x - z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  refine ⟨contDiff_const.mul (hq.neg.div_const _).exp, fun x => heatKernel_pos ht _, ?_⟩
  intro x y
  have hp : 0 < (4 * Real.pi * t) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  change heatKernel _ t (x - z) ≤ heatKernel _ t (y - z) ↔ _
  simp only [heatKernel, mul_le_mul_iff_right₀ hp, Real.exp_le_exp,
    div_le_div_iff_of_pos_right (show 0 < 4 * t by positivity), neg_le_neg_iff, ← dist_eq_norm]
  exact sq_le_sq₀ dist_nonneg dist_nonneg

private lemma bump_derivative {K : ℝ} (hK : 0 < K) (z x y : E d) :
    fderiv ℝ (bump K z) x y = -(K * bump K z x) * ⟪x - z, y⟫ := by
  let t := 1 / (2 * K)
  let A := (4 * Real.pi * t) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2)
  have hd := (((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq).const_mul
    (-(K / 2))).exp).const_mul A
  have he : bump K z = fun w : E d => A * Real.exp (-(K / 2) * ‖w - z‖ ^ 2) := by
    funext w
    change A * Real.exp (-‖w - z‖ ^ 2 / (4 * (1 / (2 * K)))) = _
    congr 2
    field_simp
    ring
  simp only [id_eq] at hd
  rw [he, hd.fderiv]
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  change A * (Real.exp (-(K / 2) * ‖x - z‖ ^ 2) * (-(K / 2) *
    (⟪x - z, y⟫ + ⟪x - z, y⟫))) = _
  ring

private lemma bump_laplacian {K : ℝ} (hK : 0 < K) (z x : E d) :
    Δ (bump K z) x = bump K z x * (dist x z ^ 2 * K ^ 2 - Module.finrank ℝ (E d) * K) := by
  let t := 1 / (2 * K)
  have ht : 0 < t := by unfold t; positivity
  have he : Δ (bump K z) x = Δ (heatKernel (E d) t) (x - z) := by
    change Δ (fun y => heatKernel (E d) t (y - z)) x = _
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]
  rw [he, laplacian_heatKernel ht, dist_eq_norm]
  change bump K z x * _ = _
  congr 1
  unfold t
  field_simp
  ring

private lemma barrier (K : Set (E d)) (hc : IsCompact K) (hD : ContinuousOn D K)
    (hp : ∀ x ∈ K, 0 < D x) (hB : ContinuousOn B K) (hq : ContinuousOn q K)
    (z : E d) (hr : 0 < r) :
    ∃ b : E d → ℝ, ContDiff ℝ 2 b ∧ (∀ x, 0 < b x) ∧
      (∀ x y, b x ≤ b y ↔ dist y z ≤ dist x z) ∧
      ∀ x ∈ K, r ≤ dist x z → op D B q b x ≤ 0 := by
  let m : ℝ := Module.finrank ℝ (E d)
  let P := fun x => (|q x| + |⟪x - z, B x⟫|) / D x + m
  have hP : ContinuousOn P K := ((hq.abs.add
    (((continuousOn_id.sub continuousOn_const).inner (𝕜 := ℝ) hB).abs)).div hD
      (fun x hx => (hp x hx).ne')).add continuousOn_const
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hP
  let k := |C| / r ^ 2 + 1
  have hk : 1 ≤ k := le_add_of_nonneg_left (by positivity)
  have hk' : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨hb, hpos, hmono⟩ := bump_props z hk'
  refine ⟨bump k z, hb, hpos, hmono, fun x hx hx' => ?_⟩
  have h := (le_abs_self (P x)).trans ((hC x hx).trans (le_abs_self C))
  have hkx : P x ≤ dist x z ^ 2 * k := by
    apply h.trans
    calc |C| ≤ r ^ 2 * k := by
          unfold k
          rw [mul_add, mul_div_cancel₀ _ (by positivity : r ^ 2 ≠ 0)]
          nlinarith
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hx' 2) hk'.le
  have hD' := hp x hx
  have hn := (div_le_iff₀ hD').mp (le_sub_iff_add_le.mpr hkx)
  have hq' : q x + k * ⟪x - z, B x⟫ ≤ k * (|q x| + |⟪x - z, B x⟫|) := by
    rw [mul_add]
    exact add_le_add ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hk))
      (mul_le_mul_of_nonneg_left (le_abs_self _) hk'.le)
  rw [op, bump_derivative hk', bump_laplacian hk']
  have hfinal := mul_le_mul_of_nonneg_right
    (hq'.trans (mul_le_mul_of_nonneg_left hn hk'.le)) (hpos x).le
  unfold m at hfinal
  linarith only [hfinal]

private lemma spread (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hD : ContinuousOn D Ω)
    (hp : ∀ x ∈ Ω, 0 < D x) (hB : ContinuousOn B Ω) (hq : ContinuousOn q Ω)
    (hpos : ∀ x ∈ Ω, 0 < q x) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hn : ∀ x ∈ closure Ω, 0 ≤ u x) (he : ∀ x ∈ Ω, 0 ≤ op D B q u x)
    (hball : closedBall z r ⊆ Ω) (hx : x ∈ ball z r) (hz : 0 < u z) : 0 < u x := by
  have hxo := hball (ball_subset_closedBall hx)
  have hzo := hball (mem_closedBall_self (dist_nonneg.trans (mem_ball.mp hx).le))
  have hc' := (hu.continuousOn.mono subset_closure).continuousAt (ho.mem_nhds hzo)
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp (hc' (lt_mem_nhds (half_lt_self hz)))
  obtain ⟨b, hb, hbpos, hmono, hbar⟩ := barrier _ (isCompact_closedBall z r) (hD.mono hball)
    (fun y hy => hp y (hball hy)) (hB.mono hball) (hq.mono hball) z hs
  let t := (u z / 2) / b z
  have ht := div_pos (half_pos hz) (hbpos z)
  have htz : t * b z = u z / 2 := div_mul_cancel₀ _ (hbpos z).ne'
  by_contra! hx0
  let w := t • b - u
  have hw : ContinuousOn w (closure Ω) :=
    (hb.continuous.continuousOn.const_smul t).sub hu.continuousOn
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn ⟨_, subset_closure hxo⟩ hw
  have hmn : t * b x - u x ≤ t * b y - u y := hm (subset_closure hxo)
  have hypos : 0 < w y := lt_of_lt_of_le (sub_pos.mpr (hx0.trans_lt (mul_pos ht (hbpos x)))) hmn
  have hyx : dist y z ≤ dist x z := (hmono _ _).mp
    (le_of_mul_le_mul_left (by linarith [hn y hy] : t * b x ≤ t * b y) ht)
  have hyb := ball_subset_closedBall (mem_ball.mpr (hyx.trans_lt (mem_ball.mp hx)))
  have hyo := hball hyb
  have hys : s ≤ dist y z := by
    by_contra! h
    have hu' : u z / 2 < u y := hsmall (mem_ball.mpr h)
    have hby := mul_le_mul_of_nonneg_left ((hmono y z).mpr (by simp)) ht.le
    change 0 < t * b y - u y at hypos
    linarith
  have hny := mem_of_superset (ho.mem_nhds hyo) subset_closure
  have hu' := hu.contDiffAt hny
  have hb' : ContDiffAt ℝ 2 (t • b) y := hb.contDiffAt.const_smul t
  have hl : 0 < op D B q w y := (mul_pos (hpos y hyo) hypos).trans_le
    (at_max (hp y hyo).le (hb'.sub hu') (hm.isLocalMax hny))
  rw [show w = t • b - u from rfl, op_sub _ _ _ hb' hu', op_smul _ _ _ hb.contDiffAt] at hl
  exact hl.not_ge (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le
    (hbar y hyb hys)).trans (he y hyo)))

/-- On a bounded connected open set with continuous coefficients and strictly positive
diffusion and reaction, let a supersolution be nonnegative and `C²` on the closure. If the
load is positive somewhere inside, the supersolution is positive throughout the interior. -/
public lemma positive (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hconn : IsConnected Ω)
    (hD : ContinuousOn D Ω) (hp : ∀ x ∈ Ω, 0 < D x) (hB : ContinuousOn B Ω)
    (hq : ContinuousOn q Ω) (hpos : ∀ x ∈ Ω, 0 < q x) (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hn : ∀ x ∈ closure Ω, 0 ≤ u x) (he : ∀ x ∈ Ω, 0 ≤ op D B q u x)
    (hsrc : ∃ x ∈ Ω, 0 < op D B q u x) : ∀ x ∈ Ω, 0 < u x := by
  let S := {x | x ∈ Ω ∧ 0 < u x}
  have hs : IsOpen S := (hu.continuousOn.mono subset_closure).isOpen_inter_preimage ho isOpen_Ioi
  have hne : (Ω ∩ S).Nonempty := by
    obtain ⟨x, hx, h⟩ := hsrc
    by_contra hempty
    have hmin : IsLocalMax (-u) x := by
      have hx0 := (hn x (subset_closure hx)).antisymm (not_lt.mp (fun h => hempty ⟨x, hx, hx, h⟩))
      filter_upwards [ho.mem_nhds hx] with y hy
      simpa only [Pi.neg_apply, ← hx0, neg_le_neg_iff] using hn _ (subset_closure hy)
    have h2 := hu.contDiffAt (mem_of_superset (ho.mem_nhds hx) subset_closure)
    have hneg := at_max (B := B) (q := q) (u := -u) (hp x hx).le h2.neg hmin
    rw [show -u = (-1 : ℝ) • u by simp, op_smul _ _ _ h2] at hneg
    have hx0 := (hn x (subset_closure hx)).antisymm (not_lt.mp (fun h => hempty ⟨x, hx, hx, h⟩))
    simp only [Pi.smul_apply, smul_eq_mul, ← hx0, mul_zero] at hneg
    linarith
  have hall : Ω ⊆ S := by
    apply hconn.isPreconnected.subset_of_closure_inter_subset hs hne
    rintro x ⟨hx, hxΩ⟩
    obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hxΩ)
    obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    have hball : closedBall z (r / 2) ⊆ Ω := by
      intro y hy
      apply hs
      rw [mem_closedBall] at hy ⊢
      linarith [dist_triangle_right y x z]
    exact ⟨hxΩ, spread ho hc hD hp hB hq hpos hu hn he hball (mem_ball.mpr hzx) hz.2⟩
  exact fun _ hx => (hall hx).2

end SmallEquilibriumBranch.Comparison
