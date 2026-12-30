/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Trace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Backward evolution by testing forward paths

The bilinear form acts on the Hilbert space of paths. Coercivity controls both a forward
test and its terminal value by the norm of the functional it defines. Extension from the
range of this map gives a backward solution. Its terminal value follows from integration
by parts, and the energy identity proves uniqueness.
-/

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

local notation "ν" => volume.restrict (Ioo 0 T)
local notation "E" => Lp V 2 ν
local notation "F" => Lp H 2 ν

private lemma represent_on_range {U : Type*} [AddCommGroup U] [Module ℝ U]
    (R : U →ₗ[ℝ] V) (f : U →ₗ[ℝ] ℝ) (C : ℝ) (hb : ∀ u, |f u| ≤ C * ‖R u‖) :
    ∃ a : V, ∀ u, ⟪a, R u⟫ = f u := by
  classical
  have hk : LinearMap.ker R ≤ LinearMap.ker f := by
    intro u hu
    have h := hb u
    rw [LinearMap.mem_ker.mp hu, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (abs_nonpos_iff.mp h)
  let g : LinearMap.range R →ₗ[ℝ] ℝ := R.rangeRestrict.liftOfSurjective
    R.surjective_rangeRestrict ⟨f, by simpa using hk⟩
  have he (u : U) : g (R.rangeRestrict u) = f u := by simp [g]
  have hg (y : LinearMap.range R) : ‖g y‖ ≤ C * ‖y‖ := by
    obtain ⟨u, rfl⟩ := R.surjective_rangeRestrict y
    rw [he, Real.norm_eq_abs]
    exact hb u
  obtain ⟨b, hb', _⟩ := exists_extension_norm_eq (LinearMap.range R) (g.mkContinuous C hg)
  refine ⟨(InnerProductSpace.toDual ℝ V).symm b, fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hb' (R.rangeRestrict u)).trans (he u)

private lemma dual_bound {X Y Z L M c : ℝ} (hc : 0 < c) (hz : 0 ≤ Z)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (he : c * X ^ 2 + Y ^ 2 / 2 ≤ X * Z) :
    L * X + M * Y ≤ (L / c + M * (1 + 1 / c)) * Z := by
  have hx : X ≤ Z / c := by
    rw [le_div_iff₀ hc]
    by_contra! h
    have hx : 0 < X := pos_of_mul_pos_left (hz.trans_lt h) hc.le
    nlinarith [mul_lt_mul_of_pos_left h hx, sq_nonneg Y]
  have hy' : Y ≤ Z + Z / c := by
    have hnon := div_nonneg hz hc.le
    nlinarith [sq_nonneg Z, sq_nonneg (Z / c), mul_le_mul_of_nonneg_right hx hz]
  calc
    _ ≤ L * (Z / c) + M * (Z + Z / c) := by gcongr
    _ = _ := by ring

/-- A forward test consists of a path in the energy space, its pivot-space derivative,
and its final value. Its absolutely continuous pivot-space representative starts at zero. -/
@[expose] public def ForwardTest (i : V →L[ℝ] H) (T : ℝ) (x : E) (y : F) (e : H) : Prop :=
  ∃ w : ℝ → H, AbsolutelyContinuousOnInterval w 0 T ∧ w 0 = 0 ∧ w T = e ∧
    (∀ᵐ t ∂ν, w t = i (x t)) ∧ ∀ᵐ t ∂ν, HasDerivAt w (y t) t

private def tests (i : V →L[ℝ] H) (T : ℝ) : Submodule ℝ (E × F × H) where
  carrier := {p | ForwardTest i T p.1 p.2.1 p.2.2}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiffOn_const.absolutelyContinuousOnInterval, rfl, rfl, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero V 2 ν] with t ht
      change (0 : H) = i ((0 : E) t)
      rw [ht, Pi.zero_apply, map_zero]
    · filter_upwards [Lp.coeFn_zero H 2 ν] with t ht
      change HasDerivAt (fun _ : ℝ => (0 : H)) ((0 : F) t) t
      rw [ht, Pi.zero_apply]
      exact hasDerivAt_const _ _
  add_mem' := by
    rintro a b ⟨u, hu, hu₀, huT, hux, huy⟩ ⟨v, hv, hv₀, hvT, hvx, hvy⟩
    refine ⟨u + v, hu.add hv, by simp [hu₀, hv₀], by simp [huT, hvT], ?_, ?_⟩
    · filter_upwards [hux, hvx, Lp.coeFn_add a.1 b.1] with t hut hvt ht
      change u t + v t = i ((a.1 + b.1) t)
      rw [hut, hvt, ht, Pi.add_apply, map_add]
    · filter_upwards [huy, hvy, Lp.coeFn_add a.2.1 b.2.1] with t hut hvt ht
      change HasDerivAt (u + v) ((a.2.1 + b.2.1) t) t
      rw [ht]
      exact hut.add hvt
  smul_mem' := by
    rintro c a ⟨u, hu, hu₀, huT, hux, huy⟩
    refine ⟨c • u, hu.const_smul c, by simp [hu₀], by simp [huT], ?_, ?_⟩
    · filter_upwards [hux, Lp.coeFn_smul c a.1] with t hut ht
      change c • u t = i ((c • a.1) t)
      rw [hut, ht, Pi.smul_apply, map_smul]
    · filter_upwards [huy, Lp.coeFn_smul c a.2.1] with t hut ht
      change HasDerivAt (c • u) ((c • a.2.1) t) t
      rw [ht]
      exact hut.const_smul c

omit [CompleteSpace V] [CompleteSpace H] in
private lemma test_energy (hT : 0 < T) {i : V →L[ℝ] H} {x : E} {y : F} {e : H}
    (ht : ForwardTest i T x y e) : ⟪i.compLpL 2 ν x, y⟫ = ‖e‖ ^ 2 / 2 := by
  obtain ⟨w, hw, hw₀, rfl, he, hd⟩ := ht
  have h := ac_energy hT hw hd (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  rw [hw₀, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  rw [h, L2.inner_def, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply integral_congr_ae
  filter_upwards [he, i.coeFn_compLpL x] with t ht hit
  rw [ht, hit, real_inner_comm]

private lemma solve_dual (hT : 0 < T) (i : V →L[ℝ] H) (A : E →L[ℝ] E)
    {c : ℝ} (hc : 0 < c) (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) (f : E) (h : H) :
    ∃ z : E, ∀ x y e, ForwardTest i T x y e →
      ⟪i.compLpL 2 ν z, y⟫ + ⟪A z - f, x⟫ = ⟪h, e⟫ := by
  let j := i.compLpL 2 ν
  let R : tests i T →ₗ[ℝ] E :=
    { toFun := fun q => j.adjoint q.val.2.1 + A.adjoint q.val.1
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_add] }
  let G : tests i T →ₗ[ℝ] ℝ :=
    { toFun := fun q => ⟪f, q.val.1⟫ + ⟪h, q.val.2.2⟫
      map_add' := by intros; simp [inner_add_right]; ring
      map_smul' := by intros; simp [real_inner_smul_right, mul_add] }
  have hR (z : E) (q : tests i T) :
      ⟪z, R q⟫ = ⟪j z, q.val.2.1⟫ + ⟪A z, q.val.1⟫ := by
    simp only [R, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hb (q : tests i T) : |G q| ≤ (‖f‖ / c + ‖h‖ * (1 + 1 / c)) * ‖R q‖ := by
    have he : c * ‖q.val.1‖ ^ 2 + ‖q.val.2.2‖ ^ 2 / 2 ≤ ‖q.val.1‖ * ‖R q‖ := by
      apply le_trans _ (real_inner_le_norm q.val.1 (R q))
      rw [hR, show ⟪j q.val.1, q.val.2.1⟫ = ‖q.val.2.2‖ ^ 2 / 2 from
        test_energy hT (i := i) q.property, add_comm]
      exact add_le_add_right (hA _) _
    exact (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)).trans (dual_bound hc (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) he))
  obtain ⟨z, hz⟩ := represent_on_range R G _ hb
  refine ⟨z, fun x y e ht => ?_⟩
  let q : tests i T := ⟨(x, y, e), ht⟩
  have ha := hz q
  rw [hR] at ha
  change ⟪i.compLpL 2 ν z, y⟫ + ⟪A z, x⟫ = ⟪f, x⟫ + ⟪h, e⟫ at ha
  rw [inner_sub_left]
  linarith

private lemma mem_time {W : Type*} [NormedAddCommGroup W] {p : ℝ → W} (hp : Continuous p) :
    MemLp p 2 ν := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) hp.continuousOn
  exact MemLp.of_bound hp.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hC _ (Ioo_subset_Icc_self ht))

omit [CompleteSpace V] [CompleteSpace H] in
private lemma tensor_test (i : V →L[ℝ] H) (v : V) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (h0 : θ 0 = 0) : ∃ x : E, ∃ y : F, ForwardTest i T x y (θ T • i v) ∧
      (∀ᵐ t ∂ν, x t = θ t • v) ∧ ∀ᵐ t ∂ν, y t = deriv θ t • i v := by
  have hd := contDiff_infty_iff_deriv.mp hθ
  have hx : MemLp (fun t => θ t • v) 2 ν := mem_time (p := fun t => θ t • v)
    (hθ.continuous.smul continuous_const)
  have hy : MemLp (fun t => deriv θ t • i v) 2 ν := mem_time (p := fun t => deriv θ t • i v)
    (hd.2.continuous.smul continuous_const)
  refine ⟨hx.toLp _, hy.toLp _, ⟨fun t => θ t • i v, ?_, by simp [h0], rfl, ?_, ?_⟩,
    hx.coeFn_toLp, hy.coeFn_toLp⟩
  · have hc : AbsolutelyContinuousOnInterval θ 0 T :=
      (hθ.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
    exact hc.smul (show AbsolutelyContinuousOnInterval (fun _ : ℝ => i v) 0 T from
      contDiffOn_const.absolutelyContinuousOnInterval)
  · filter_upwards [hx.coeFn_toLp] with t ht
    rw [ht, map_smul]
  · filter_upwards [hy.coeFn_toLp] with t ht
    rw [ht]
    exact (hd.1 t).hasDerivAt.smul_const (i v)

omit [CompleteSpace V] [CompleteSpace H] in
private lemma tensor_integral (i : V →L[ℝ] H) (z g : E) (v : V) (θ : ℝ → ℝ)
    {x : E} {y : F} (hx : ∀ᵐ t ∂ν, x t = θ t • v) (hy : ∀ᵐ t ∂ν, y t = deriv θ t • i v) :
    (∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + ⟪g t, v⟫ * θ t) =
      ⟪i.compLpL 2 ν z, y⟫ + ⟪g, x⟫ := by
  rw [L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hx, hy, i.coeFn_compLpL z] with t ht ht' hit
  rw [ht, ht', hit, real_inner_smul_right, real_inner_smul_right, mul_comm (θ t),
    mul_comm (deriv θ t)]

/-- The time derivative of `i† i z` equals `g` in the sense of scalar distributions. -/
@[expose] public def WeakTimeEquation (i : V →L[ℝ] H) (T : ℝ) (z g : E) : Prop :=
  ∀ v : V, ∀ θ, IsTimeTest T θ →
    ∫ t in Ioo 0 T, ⟪i (z t), i v⟫ * deriv θ t + ⟪g t, v⟫ * θ t = 0

omit [CompleteSpace V] [CompleteSpace H] in
private lemma equation_of_dual (i : V →L[ℝ] H) {z g : E} {h : H}
    (hd : ∀ x y e, ForwardTest i T x y e → ⟪i.compLpL 2 ν z, y⟫ + ⟪g, x⟫ = ⟪h, e⟫) :
    WeakTimeEquation i T z g := by
  intro v θ hθ
  have he (t : ℝ) (ht : t ∉ Ioo 0 T) : θ t = 0 := by
    by_contra hne
    exact ht (hθ.2.2 (subset_closure (show t ∈ Function.support θ from hne)))
  obtain ⟨x, y, ht, hx, hy⟩ := tensor_test (T := T) i v θ hθ.1 (he 0 (by simp))
  rw [tensor_integral i z g v θ hx hy, hd x y _ ht, he T (by simp), zero_smul, inner_zero_right]

private lemma terminal_of_dual (hT : 0 < T) (i : V →L[ℝ] H) (hi : DenseRange i)
    {z g : E} {h : H} {u : ℝ → H} (hu : ContinuousOn u (Icc 0 T))
    (he : ∀ᵐ t ∂ν, u t = i (z t)) (hw : WeakTimeEquation i T z g)
    (hd : ∀ x y e, ForwardTest i T x y e → ⟪i.compLpL 2 ν z, y⟫ + ⟪g, x⟫ = ⟪h, e⟫) :
    u T = h := by
  apply ext_inner_right ℝ
  intro w
  refine hi.induction_on w (p := fun a => ⟪u T, a⟫ = ⟪h, a⟫)
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro v
  obtain ⟨x, y, ht, hx, hy⟩ := tensor_test (T := T) i v id contDiff_id rfl
  have hpair := trace_pairing hT i (Lp.memLp z) (Lp.memLp g) hw hu he v
    (show ContDiff ℝ ∞ (id : ℝ → ℝ) from contDiff_id)
  rw [tensor_integral i z g v id hx hy, hd x y _ ht, real_inner_smul_right,
    id_eq, id_eq, mul_zero, sub_zero, mul_comm T] at hpair
  exact mul_right_cancel₀ hT.ne' hpair.symm

omit [CompleteSpace V] [CompleteSpace H] in
private lemma equation_sub {i : V →L[ℝ] H} {z g z' g' : E}
    (hw : WeakTimeEquation i T z g) (hw' : WeakTimeEquation i T z' g') :
    WeakTimeEquation i T (z - z') (g - g') := by
  intro v θ hθ
  have h0 : θ 0 = 0 := by
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hθ.2.2
      (subset_closure (show (0 : ℝ) ∈ Function.support θ from hne))).1
  obtain ⟨x, y, _, hx, hy⟩ := tensor_test (T := T) i v θ hθ.1 h0
  have h := (tensor_integral i z g v θ hx hy).symm.trans (hw v θ hθ)
  have h' := (tensor_integral i z' g' v θ hx hy).symm.trans (hw' v θ hθ)
  rw [tensor_integral i _ _ v θ hx hy, map_sub, inner_sub_left, inner_sub_left]
  linarith

private lemma zero_of_terminal_zero (hT : 0 < T) (i : V →L[ℝ] H) (hi : Function.Injective i)
    (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c) (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫)
    {z : E} {u : ℝ → H} (hu : ContinuousOn u (Icc 0 T))
    (he : ∀ᵐ t ∂ν, u t = i (z t)) (h0 : u T = 0) (hw : WeakTimeEquation i T z (A z)) :
    z = 0 := by
  obtain ⟨w, hcw, hwe, henergy⟩ := exists_energy_trace hT i hi (Lp.memLp z) (Lp.memLp (A z)) hw
  have hwu : w =ᵐ[volume.restrict (Icc 0 T)] u := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hwe, he] with t ht ht'
    exact ht.trans ht'.symm
  have heq := Measure.eqOn_of_ae_eq hwu hcw hu (by rw [interior_Icc, closure_Ioo hT.ne])
  have hn := henergy 0 (left_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le) hT.le
  rw [heq (right_mem_Icc.mpr hT.le), h0, norm_zero, ← L2.inner_def] at hn
  by_contra hz
  have hpos := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hz))
  nlinarith [hA z, sq_nonneg ‖w 0‖]

/-- Let `T > 0` and let `i` be a bounded linear injection of real Hilbert spaces with dense
range. For a bounded coercive linear operator on square-integrable paths and a square-integrable
source `f`, the backward problem `(i† i z)' = A z - f` has a continuous pivot representative
with terminal value `h`. It satisfies the identity for all forward tests. The interior
equation and the terminal value of the continuous representative determine `z` uniquely. -/
public theorem solve_backward (hT : 0 < T) (i : V →L[ℝ] H) (hi : Function.Injective i)
    (hr : DenseRange i) (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫) (f : E) (h : H) :
    ∃ (z : E) (u : ℝ → H), ContinuousOn u (Icc 0 T) ∧ (∀ᵐ t ∂ν, u t = i (z t)) ∧
      u T = h ∧ WeakTimeEquation i T z (A z - f) ∧
      (∀ x y e, ForwardTest i T x y e → ⟪i.compLpL 2 ν z, y⟫ + ⟪A z - f, x⟫ = ⟪h, e⟫) ∧
      ∀ (z' : E) (u' : ℝ → H), ContinuousOn u' (Icc 0 T) → (∀ᵐ t ∂ν, u' t = i (z' t)) →
        u' T = h → WeakTimeEquation i T z' (A z' - f) → z' = z := by
  obtain ⟨z, hd⟩ := solve_dual hT i A hc hA f h
  have hw := equation_of_dual i hd
  obtain ⟨u, hu, he, _⟩ := exists_energy_trace hT i hi (Lp.memLp z) (Lp.memLp (A z - f)) hw
  have ht := terminal_of_dual hT i hr hu he hw hd
  refine ⟨z, u, hu, he, ht, hw, hd, ?_⟩
  intro z' u' hu' he' ht' hw'
  apply sub_eq_zero.mp
  apply zero_of_terminal_zero hT i hi A hc hA (hu'.sub hu)
  · filter_upwards [he', he, Lp.coeFn_sub z' z] with t ht₁ ht₂ ht₃
    change (z' - z) t = z' t - z t at ht₃
    change u' t - u t = _
    rw [ht₁, ht₂, ht₃, map_sub]
  · simp [ht', ht]
  · simpa only [map_sub, sub_sub_sub_cancel_right] using equation_sub hw' hw

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
