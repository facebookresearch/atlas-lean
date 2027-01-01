/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.TietzeExtension
import MathlibExt.Analysis.Calculus.GreensTheorem
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Topology.Geometric.JordanCurve

/-!
# The strict-sign Bendixson criterion

A vector field has zero flux across its own trajectories. A nonconstant periodic orbit
would enclose a region of positive area, where divergence of strict sign has nonzero integral.
-/

namespace MathlibExt.Analysis.ODE.PlanarFlowStability

open Set Metric Bornology Filter Function MeasureTheory
open scoped _root_.Topology

private abbrev Plane := ℝ × ℝ

-- A continuous logarithm around an omitted point extends from the frontier by Tietze.
-- Gluing its exponential to the identity would omit that point, contrary to Brouwer.
private theorem bounded_frontier_fills {D R : Set Plane} (hD : IsBounded D)
    (hR : IsOpen R) (hS : IsSimplyConnected R) (hb : frontier D ⊆ R) : D ⊆ R := by
  classical
  intro p hp
  by_contra hpR
  let e := Complex.equivRealProdCLM
  let c (x : Plane) := e.symm (x - p)
  have hc : Continuous c := e.symm.continuous.comp (continuous_id.sub continuous_const)
  have hn : 0 ∉ c '' R := by
    rintro ⟨x, hx, he⟩
    have hx0 : x - p = 0 := e.symm.injective (he.trans e.symm.map_zero.symm)
    exact hpR (sub_eq_zero.mp hx0 ▸ hx)
  obtain ⟨l, hl, hel⟩ := Complex.exists_continuousOn_eqOn_exp_comp hS hR hc.continuousOn hn
  let b : C(↥(frontier D), Plane) := ⟨_, e.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp (hl.mono hb))⟩
  obtain ⟨L, hL⟩ := b.exists_restrict_eq isClosed_frontier
  let g (x : Plane) := e (Complex.exp (e.symm (L x))) + p
  have hg : Continuous g := (e.continuous.comp (Complex.continuous_exp.comp
    (e.symm.continuous.comp L.continuous))).add continuous_const
  have hagree {x : Plane} (hx : x ∈ frontier D) : g x = x := by
    have he : L x = e (l x) := DFunLike.congr_fun hL ⟨x, hx⟩
    change e (Complex.exp (e.symm (L x))) + p = x
    rw [he, e.symm_apply_apply, show Complex.exp (l x) = e.symm (x - p) from hel (hb hx),
      e.apply_symm_apply, sub_add_cancel]
  let H := D.piecewise g id
  have hH : Continuous H := hg.piecewise (fun x hx => hagree hx) continuous_id
  let A (x : Plane) := x - H x + p
  have hA : Continuous A := (continuous_id.sub hH).add continuous_const
  have hbd : IsBounded (insert p (A '' closure D)) :=
    ((hD.isCompact_closure.image hA).insert p).isBounded
  obtain ⟨r, hr⟩ := hbd.subset_closedBall (0 : Plane)
  have hAr (x : Plane) : A x ∈ closedBall 0 r := by
    apply hr
    by_cases hx : x ∈ D
    · exact Or.inr ⟨x, subset_closure hx, rfl⟩
    · left
      simp [A, H, hx]
  obtain ⟨x, -, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall 0 r) (convex_closedBall 0 r) ⟨_, hAr p⟩ hA.continuousOn
    (fun x _ => hAr x)
  change x - H x + p = x at hfix
  have hHp : H x = p := by
    apply add_left_cancel (a := x - H x)
    simpa only [sub_add_cancel] using hfix.symm
  by_cases hx : x ∈ D
  · simp [H, hx, g] at hHp
  · have hxp : x = p := by simpa [H, hx] using hHp
    exact hx (hxp ▸ hp)

-- Local Lipschitz uniqueness makes the coincidence set of two solutions open and closed.
private theorem trajectories_eq {R : Set Plane} {F : Plane → Plane} {γ η : ℝ → Plane}
    (hR : IsOpen R) (hF : ContDiffOn ℝ 1 F R) (hγ : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hη : ∀ t, HasDerivAt η (F (η t)) t) (hr : ∀ t, γ t ∈ R)
    {a : ℝ} (h : γ a = η a) : γ = η := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hd := continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt
  have ho : IsOpen {t | γ t = η t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨K, V, hV, hl⟩ := (hF.contDiffAt (hR.mem_nhds (hr t))).exists_lipschitzOnWith
    have hV' : V ∈ 𝓝 (η t) := ht ▸ hV
    exact ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => V)
      (Eventually.of_forall fun _ => hl)
      (by filter_upwards [hc.continuousAt hV] with u hu using ⟨hγ u, hu⟩)
      (by filter_upwards [hd.continuousAt hV'] with u hu using ⟨hη u, hu⟩) ht
  have hu := (show IsClopen {t | γ t = η t} from ⟨isClosed_eq hc hd, ho⟩).eq_univ ⟨a, h⟩
  exact funext (Set.eq_univ_iff_forall.mp hu)

private def orbitPeriods (γ : ℝ → Plane) : AddSubgroup ℝ where
  carrier := {s | Periodic γ s}
  zero_mem' := by simp [Periodic]
  add_mem' := fun ha hb => ha.add_period hb
  neg_mem' := fun ha => ha.neg

-- The periods form a nondense subgroup of the line; its positive generator gives one lap.
private theorem simple_period {R : Set Plane} {F : Plane → Plane} {γ : ℝ → Plane}
    (hR : IsOpen R) (hF : ContDiffOn ℝ 1 F R) (hγ : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hr : ∀ t, γ t ∈ R) (hp : ∃ T > 0, Periodic γ T) (hn : ∃ t, γ t ≠ γ 0) :
    ∃ T > 0, Periodic γ T ∧ ∀ {s t}, γ s = γ t → t - s ∈ AddSubgroup.zmultiples T := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨u, hu⟩ := hn
  have hnd : ¬ Dense (orbitPeriods γ : Set ℝ) := by
    intro hd
    have he : γ = fun _ => γ 0 := Continuous.ext_on hd hc continuous_const fun s hs => by
      simpa using (show Periodic γ s from hs) 0
    exact hu (congrFun he u)
  obtain ⟨g, hg⟩ := (orbitPeriods γ).isAddCyclic_iff_exists_zmultiples_eq.mp
    ((orbitPeriods γ).dense_or_isCyclic.resolve_left hnd)
  have he : AddSubgroup.zmultiples |g| = orbitPeriods γ := by
    rcases le_or_gt 0 g with h | h
    · simpa only [abs_of_nonneg h] using hg
    · simpa only [abs_of_neg h, AddSubgroup.zmultiples_neg] using hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, hpT⟩ := hp
    have hm : T ∈ orbitPeriods γ := hpT
    rw [← hg] at hm
    simp [hT.ne'] at hm
  refine ⟨|g|, abs_pos.mpr hg0, ?_, ?_⟩
  · change |g| ∈ orbitPeriods γ
    rw [← he]
    exact AddSubgroup.mem_zmultiples _
  · intro s t hst
    rw [he]
    have hshift := trajectories_eq hR hF hγ
      (η := fun u => γ (u + (t - s)))
      (fun u => (hγ _).comp_add_const u (t - s)) hr (a := s) (by simpa using hst)
    exact fun u => (congrFun hshift u).symm

-- Pass to time modulo the primitive period and apply Jordan separation to the embedded circle.
private theorem orbit_regions {γ : ℝ → Plane} {T : ℝ} (hT : 0 < T) (hc : Continuous γ)
    (hp : Periodic γ T) (hi : ∀ {s t}, γ s = γ t → t - s ∈ AddSubgroup.zmultiples T) :
    InjOn γ (Ico 0 T) ∧ γ '' Icc 0 T = range γ ∧ ∃ D V : Set Plane, IsOpen D ∧ IsOpen V ∧
      D.Nonempty ∧ IsBounded D ∧ Disjoint D V ∧ D ∪ V = (range γ)ᶜ ∧
      frontier D = range γ ∧ frontier V = range γ := by
  have hpos : Fact (0 < T) := ⟨hT⟩
  have heq {s t : ℝ} (h : γ s = γ t) : (t : AddCircle T) = (s : AddCircle T) := by
    apply sub_eq_zero.mp
    rw [← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    exact hi h
  have hin : InjOn γ (Ico 0 T) := by
    intro s hs t ht h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := T) (a := 0)
      (by simpa using hs) (by simpa using ht)).mp (heq h).symm
  have hiim : γ '' Icc 0 T = range γ := by
    apply Subset.antisymm (image_subset_range ..)
    rintro _ ⟨s, rfl⟩
    let u := toIcoMod hT 0 s
    have hu : u ∈ Ico 0 T := by simpa [u] using toIcoMod_mem_Ico hT 0 s
    refine ⟨u, Ico_subset_Icc_self hu, ?_⟩
    simpa only [u, ← self_sub_toIcoDiv_zsmul] using hp.sub_zsmul_eq (toIcoDiv hT 0 s) (x := s)
  let z := Complex.equivRealProdCLM
  let e := AddCircle.homeomorphCircle hT.ne'
  let f (x : Circle) : ℂ := z.symm (hp.lift (e.symm x))
  have hq : Continuous hp.lift := continuous_quot_lift _ hc
  have hf : Continuous f := z.symm.continuous.comp (hq.comp e.symm.continuous)
  have hinjf : Injective f := by
    intro x y h
    apply e.symm.injective
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e.symm x)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e.symm y)
    change z.symm (hp.lift (e.symm x)) = z.symm (hp.lift (e.symm y)) at h
    rw [← hs, ← ht] at h ⊢
    exact (heq (z.symm.injective h)).symm
  obtain ⟨D, V, hD, hV, hn, -, hb, -, hj, hu, hfD, hfV⟩ :=
    MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation f hf hinjf
  have him : z.symm ⁻¹' range f = range γ := by
    ext p
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (e.symm x)
      apply mem_range.mpr
      refine ⟨s, z.symm.injective ?_⟩
      change f x = z.symm p at hx
      simpa only [f, ← hs, hp.lift_coe] using hx
    · rintro ⟨s, rfl⟩
      exact ⟨e (s : AddCircle T), by simp [f]⟩
  refine ⟨hin, hiim, z.symm ⁻¹' D, z.symm ⁻¹' V, hD.preimage z.symm.continuous,
    hV.preimage z.symm.continuous, hn.nonempty.preimage z.symm.surjective, ?_, hj.preimage _,
    ?_, ?_, ?_⟩
  · rw [show z.symm ⁻¹' D = z '' D from z.toEquiv.image_eq_preimage_symm D |>.symm]
    exact z.toContinuousLinearMap.lipschitzWith.isBounded_image hb
  · rw [← preimage_union, hu, preimage_compl]
    exact congrArg compl him
  · exact (z.symm.toHomeomorph.preimage_frontier D).symm.trans
      ((congrArg (preimage z.symm) hfD).trans him)
  · exact (z.symm.toHomeomorph.preimage_frontier V).symm.trans
      ((congrArg (preimage z.symm) hfV).trans him)

private def rot (v : Plane) : Plane := (-v.2, v.1)
private noncomputable def collar (γ : ℝ → Plane) (p : Plane) : Plane :=
  γ p.1 + p.2 • rot (deriv γ p.1)

-- Time and signed normal displacement give local coordinates at each regular point.
private theorem collar_chart {γ : ℝ → Plane} (hc : ContDiff ℝ 2 γ)
    (t : ℝ) (hn : deriv γ t ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = collar γ ∧ (t, 0) ∈ e.source := by
  let v := deriv γ t
  let w := rot v
  let N : ℝ → Plane := fun s => rot (deriv γ s)
  have hd : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hc).2.2
  have hN : ContDiff ℝ 1 N := (hd.snd.neg).prodMk hd.fst
  have hγ := (hc.differentiable (by decide) t).hasDerivAt
  have hsm := (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).smul
    ((hN.differentiable one_ne_zero t).hasFDerivAt.comp (t, 0)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))))
  let L := (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hL : HasFDerivAt (collar γ) L (t, 0) := by
    convert! (hγ.hasFDerivAt.comp (t, 0) hasFDerivAt_fst).add hsm using 1
    simp only [zero_smul, zero_add]
    rfl
  have hinj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨a, b⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change a * v.1 + b * -v.2 = 0 at h₁
    change a * v.2 + b * v.1 = 0 at h₂
    have hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
      intro hz
      exact hn (Prod.ext (by nlinarith [sq_nonneg v.2] : v.1 = 0)
        (by nlinarith [sq_nonneg v.1] : v.2 = 0))
    apply Prod.ext
    · apply (mul_eq_zero.mp (show a * (v.1 ^ 2 + v.2 ^ 2) = 0 by
        linear_combination v.1 * h₁ + v.2 * h₂)).resolve_right hv
    · apply (mul_eq_zero.mp (show b * (v.1 ^ 2 + v.2 ^ 2) = 0 by
        linear_combination v.1 * h₂ - v.2 * h₁)).resolve_right hv
  let E := (L.toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv
  have hE : HasFDerivAt (collar γ) (E : Plane →L[ℝ] Plane) (t, 0) := hL
  have hcd : ContDiff ℝ 1 (collar γ) := (hc.of_le (by decide) |>.comp contDiff_fst).add
    (contDiff_snd.smul (hN.comp contDiff_fst))
  have hstrict := hcd.contDiffAt.hasStrictFDerivAt hE one_ne_zero
  exact ⟨hstrict.toOpenPartialHomeomorph _, rfl, hstrict.mem_toOpenPartialHomeomorph_source⟩

private theorem trace_local {γ : ℝ → Plane} {a b t : ℝ} (hc : Continuous γ)
    (hcl : γ a = γ b) (hi : InjOn γ (Ico a b)) (ht : t ∈ Ioo a b) {W : Set ℝ}
    (hW : IsOpen W) (htW : t ∈ W) :
    ∀ᶠ y in 𝓝 (γ t), y ∈ γ '' Icc a b → y ∈ γ '' W := by
  let Z := γ '' (Icc a b \ W)
  have hZ : IsClosed Z := ((isCompact_Icc.diff hW).image hc).isClosed
  have hn : γ t ∉ Z := by
    rintro ⟨u, ⟨hu, huW⟩, he⟩
    rcases hu.2.lt_or_eq with h | rfl
    · exact huW (hi ⟨hu.1, h⟩ ⟨ht.1.le, ht.2⟩ he ▸ htW)
    · exact ht.1.ne (hi ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ (hcl.trans he))
  filter_upwards [hZ.isOpen_compl.mem_nhds hn] with y hy
  rintro ⟨u, hu, rfl⟩
  by_cases h : u ∈ W
  · exact ⟨u, h, rfl⟩
  · exact (hy ⟨u, ⟨hu, h⟩, rfl⟩).elim

private def side (H : Plane → Plane) (D : Set Plane) (t : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, H (t, ε) ∈ D

-- A small coordinate rectangle is divided by the trace into two connected half-rectangles.
-- Each complementary region meets the rectangle, so the two halves belong to opposite regions.
private theorem chart_sides {γ : ℝ → Plane} {a b t : ℝ} {D V : Set Plane} {H : Plane → Plane}
    (hc : Continuous γ) (hcl : γ a = γ b) (hi : InjOn γ (Ico a b)) (ht : t ∈ Ioo a b)
    (hD : IsOpen D) (hV : IsOpen V) (hj : Disjoint D V) (hu : D ∪ V = (γ '' Icc a b)ᶜ)
    (hfd : frontier D = γ '' Icc a b) (hfv : frontier V = γ '' Icc a b)
    (hfull : ∀ s, γ s ∈ γ '' Icc a b)
    (h0 : ∀ u, H (u, 0) = γ u) (e : OpenPartialHomeomorph Plane Plane)
    (he : (e : Plane → Plane) = H) (htE : (t, 0) ∈ e.source) :
    (∀ᶠ u in 𝓝 t, side H D u ∧ side (fun p => H (p.1, -p.2)) V u) ∨
      (∀ᶠ u in 𝓝 t, side H V u ∧ side (fun p => H (p.1, -p.2)) D u) := by
  let W : Set ℝ := (fun u => (u, (0 : ℝ))) ⁻¹' e.source
  have hoW : IsOpen W := e.open_source.preimage (continuous_id.prodMk continuous_const)
  have htr := trace_local hc hcl hi ht hoW htE
  have hcont : ContinuousAt H (t, 0) := he ▸ e.continuousAt htE
  have hpre : ∀ᶠ p in 𝓝 (t, (0:ℝ)), p ∈ e.source ∧ (H p ∈ γ '' Icc a b → H p ∈ γ '' W) :=
    Filter.Eventually.and (e.open_source.mem_nhds htE) (hcont (h0 t ▸ htr))
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff_ball.mp hpre
  let I := ball t r
  let P := I ×ˢ Ioo 0 r
  let M := I ×ˢ Ioo (-r) 0
  have rect_iff {p : Plane} : p ∈ ball (t, (0 : ℝ)) r ↔ p.1 ∈ I ∧ |p.2| < r := by
    change max (dist p.1 t) (dist p.2 0) < r ↔ dist p.1 t < r ∧ |p.2| < r
    simp only [max_lt_iff, Real.dist_eq, sub_zero]
  have hrect {p : Plane} (hx : p.1 ∈ I) (hy : |p.2| < r) : p ∈ ball (t, (0 : ℝ)) r :=
    rect_iff.mpr ⟨hx, hy⟩
  have hn {p : Plane} (hx : p.1 ∈ I) (hy : |p.2| < r) (hne : p.2 ≠ 0) : H p ∈ D ∪ V := by
    rw [hu]
    intro hmem
    obtain ⟨hs, ht'⟩ := hrp p (hrect hx hy)
    obtain ⟨u, hu', heu⟩ := ht' hmem
    have heq : e (u, 0) = e p := by rw [he, h0, heu]
    exact hne (congrArg Prod.snd (e.injOn hu' hs heq).symm)
  have hp' : ∀ p ∈ P, |p.2| < r := fun p hp => by rw [abs_of_pos hp.2.1]; exact hp.2.2
  have hm' : ∀ p ∈ M, |p.2| < r := fun p hp => by rw [abs_of_neg hp.2.2]; linarith [hp.2.1]
  have hI : IsPreconnected I := (convex_ball t r).isPreconnected
  have hpD := (hI.prod isPreconnected_Ioo).image H
    ((he ▸ e.continuousOn).mono (fun p (hp : p ∈ P) => (hrp p (hrect hp.1 (hp' p hp))).1))
  have hmD := (hI.prod isPreconnected_Ioo).image H
    ((he ▸ e.continuousOn).mono (fun p (hp : p ∈ M) => (hrp p (hrect hp.1 (hm' p hp))).1))
  have hp_or := hpD.subset_or_subset hD hV hj
    (image_subset_iff.mpr fun p (hp : p ∈ P) => hn hp.1 (hp' p hp) hp.2.1.ne')
  have hm_or := hmD.subset_or_subset hD hV hj
    (image_subset_iff.mpr fun p (hp : p ∈ M) => hn hp.1 (hm' p hp) hp.2.2.ne)
  have hits (S : Set Plane) (hf : frontier S = γ '' Icc a b) :
      ∃ p ∈ ball (t, (0 : ℝ)) r, H p ∈ S := by
    have hf' : γ t ∈ closure S := frontier_subset_closure (hf ▸ ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    have hN : H '' ball (t, (0 : ℝ)) r ∈ 𝓝 (γ t) := by
      rw [← h0 t, ← he, ← e.map_nhds_eq htE]
      exact Filter.image_mem_map (ball_mem_nhds _ hr)
    obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ := mem_closure_iff_nhds.mp hf' _ hN
    exact ⟨p, hp, hy⟩
  have split {p : Plane} (hp : p ∈ ball (t, (0 : ℝ)) r) (hm : H p ∈ D ∪ V) : p ∈ P ∨ p ∈ M := by
    have hxy := rect_iff.mp hp
    rcases lt_trichotomy 0 p.2 with h | h | h
    · exact Or.inl ⟨hxy.1, h, (le_abs_self _).trans_lt hxy.2⟩
    · exfalso
      rw [hu] at hm
      have hzero : H p = γ p.1 := by
        obtain ⟨u, ε⟩ := p
        change 0 = ε at h
        subst ε
        exact h0 u
      exact hm (hzero ▸ hfull p.1)
    · exact Or.inr ⟨hxy.1, by linarith [neg_abs_le p.2], h⟩
  have opp (S Q : Set Plane) (hQ : frontier Q = γ '' Icc a b) (hsq : Disjoint Q S)
      (hQsub : Q ⊆ D ∪ V) (hP : H '' P ⊆ S) (hM : H '' M ⊆ S) : False := by
    obtain ⟨p, hp, hq⟩ := hits Q hQ
    rcases split hp (hQsub hq) with h | h
    · exact hsq.le_bot ⟨hq, hP (mem_image_of_mem _ h)⟩
    · exact hsq.le_bot ⟨hq, hM (mem_image_of_mem _ h)⟩
  have posSide {S : Set Plane} {u : ℝ} (hx : u ∈ I) (h : H '' P ⊆ S) : side H S u :=
    ⟨r, hr, fun ε hε => h (mem_image_of_mem _ ⟨hx, hε⟩)⟩
  have negSide {S : Set Plane} {u : ℝ} (hx : u ∈ I) (h : H '' M ⊆ S) :
      side (fun p => H (p.1, -p.2)) S u :=
    ⟨r, hr, fun ε hε => h (mem_image_of_mem _ ⟨hx, neg_lt_neg hε.2, neg_lt_zero.mpr hε.1⟩)⟩
  rcases hp_or with hp | hp <;> rcases hm_or with hm | hm
  · exact (opp D V hfv hj.symm subset_union_right hp hm).elim
  · exact Or.inl (by filter_upwards [ball_mem_nhds t hr] with u huI using
                      ⟨posSide huI hp, negSide huI hm⟩)
  · exact Or.inr (by filter_upwards [ball_mem_nhds t hr] with u huI using
                      ⟨posSide huI hp, negSide huI hm⟩)
  · exact (opp V D hfd hj subset_union_left hp hm).elim

-- Connectedness of the time interval prevents the two sides from interchanging.
private theorem global_side {a b : ℝ} {H : Plane → Plane} {D V : Set Plane}
    (hj : Disjoint D V)
    (h : ∀ t ∈ Ioo a b,
      (∀ᶠ u in 𝓝 t, side H D u ∧ side (fun p => H (p.1, -p.2)) V u) ∨
      (∀ᶠ u in 𝓝 t, side H V u ∧ side (fun p => H (p.1, -p.2)) D u)) :
    (∀ t ∈ Ioo a b, side H D t) ∨ (∀ t ∈ Ioo a b, side (fun p => H (p.1, -p.2)) D t) := by
  let P := interior {u | side H D u}
  let Q := interior {u | side H V u ∧ side (fun p => H (p.1, -p.2)) D u}
  have hc : Ioo a b ⊆ P ∪ Q := by
    intro t ht
    rcases h t ht with h | h
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (h.mono fun u hu => hu.1))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr h)
  have hd : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    obtain ⟨r, hr, h₁⟩ := (interior_subset hu : side H D u)
    obtain ⟨s, hs, h₂⟩ := (interior_subset hv : side H V u ∧ _).1
    obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hr hs)
    exact Set.disjoint_left.mp hj (h₁ ε ⟨hε, lt_of_lt_of_le hε' (min_le_left ..)⟩)
      (h₂ ε ⟨hε, lt_of_lt_of_le hε' (min_le_right ..)⟩)
  rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hd hc with hp | hq
  · exact Or.inl fun t ht => interior_subset (hp ht)
  · exact Or.inr fun t ht => (interior_subset (hq ht) : side H V t ∧ _).2

open MathlibExt.Probability.FokkerPlanck (divergence pderiv)

private noncomputable abbrev planeDiv (f g : Plane → ℝ) (p : Plane) : ℝ :=
  divergence (fun v : Fin 2 → ℝ => ![f (v 0, v 1), g (v 0, v 1)]) ![p.1, p.2]

-- Translate the coordinate divergence on pairs of real indices to derivatives on the product plane.
private theorem planeDiv_eq {p : Plane} {f g : Plane → ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) : planeDiv f g p =
      fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) := by
  let c (x : Fin 2 → ℝ) : Plane := (x 0, x 1)
  let C := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
  have he : c ![p.1, p.2] = p := by simp [c]
  have hd : HasFDerivAt c C ![p.1, p.2] := C.hasFDerivAt
  have h1 := (he ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f p) (c ![p.1, p.2])).comp _ hd
  have h2 := (he ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g p) (c ![p.1, p.2])).comp _ hd
  change (∑ i : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  change fderiv ℝ (f ∘ c) _ _ + fderiv ℝ (g ∘ c) _ _ = _
  rw [h1.fderiv, h2.fderiv]
  simp [C, ContinuousLinearMap.comp_apply]

private theorem integral_pos_on_open {D : Set Plane} {q : Plane → ℝ} (hD : IsOpen D)
    (hn : D.Nonempty) (hint : IntegrableOn q D) (hq : ∀ x ∈ D, 0 < q x) :
    0 < ∫ x in D, q x := by
  have hpos : ∀ᵐ x ∂volume.restrict D, 0 < q x :=
    (ae_restrict_mem hD.measurableSet).mono fun x hx => hq x hx
  apply (setIntegral_pos_iff_support_of_nonneg_ae (hpos.mono fun x hx => hx.le) hint).mpr
  exact (hD.measure_pos volume hn).trans_le (measure_mono fun x hx => ⟨(hq x hx).ne', hx⟩)

-- Apply Green’s theorem with coefficients minus the vertical and plus the horizontal velocity.
private theorem flux_vanishes {R D : Set Plane} {f g : Plane → ℝ} {γ : ℝ → Plane}
    {T : ℝ} (hR : IsOpen R) (hDR : D ⊆ R) (hb : IsBounded D) (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R) (hT : 0 < T)
    (hc : ContDiff ℝ 1 γ) (hcl : γ 0 = γ T) (hi : InjOn γ (Ico 0 T))
    (hfr : γ '' Icc 0 T = frontier D) (hr : ∀ t, γ t ∈ R)
    (hn : ∀ t, deriv γ t ≠ 0)
    (hleft : ∀ t ∈ Ioo 0 T, ∃ δ > (0 : ℝ), ∀ ε ∈ Ioo 0 δ,
      γ t + ε • (-(deriv γ t).2, (deriv γ t).1) ∈ D)
    (hflux : ∀ t, -g (γ t) * (deriv γ t).1 + f (γ t) * (deriv γ t).2 = 0) :
    (∫ p in D, planeDiv f g p) = 0 := by
  classical
  have hsimp (t : ℝ) (ht : t ∈ Ioo 0 T) : γ t ≠ γ 0 := fun h =>
    ht.1.ne' (hi ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hT⟩ h)
  have hgreen := MetaMathlibExt.greens_theorem R D 0 T γ (-g) f hR hDR hb hD.measurableSet
    hg.neg hf hT hc.continuous.continuousOn hcl hi hsimp hfr (fun t _ => hr t)
    ⟨{0, T}, by simp, by simp, by
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact left_mem_Icc.mpr hT.le
      · exact right_mem_Icc.mpr hT.le,
      hc.contDiffOn, fun _ _ _ _ _ _ => hc.contDiffOn, fun t ht => by
        obtain ⟨δ, hδ, h⟩ := hleft t ht.1
        exact ⟨hn t, δ, hδ, fun ε hε hεδ => h ε ⟨hε, hεδ⟩⟩⟩
  have hline (t : ℝ) : -g (γ t) * deriv (fun u => (γ u).1) t +
      f (γ t) * deriv (fun u => (γ u).2) t = 0 := by
    have hd := (hc.differentiable one_ne_zero t).hasDerivAt
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    exact (congrArg₂ (fun x y => -g (γ t) * x + f (γ t) * y) h1.deriv h2.deriv).trans (hflux t)
  have harea (p : Plane) (hp : p ∈ D) : deriv (fun x => f (x, p.2)) p.1 -
      deriv (fun y => -g (p.1, y)) p.2 = planeDiv f g p := by
    have hfx := (hf.contDiffAt (hR.mem_nhds (hDR hp))).differentiableAt one_ne_zero
    have hgy := (hg.contDiffAt (hR.mem_nhds (hDR hp))).differentiableAt one_ne_zero
    have dx : HasDerivAt (fun x => (x, p.2)) (1, 0) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const ..)
    have dy : HasDerivAt (fun y => (p.1, y)) (0, 1) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const ..) (hasDerivAt_id' _)
    rw [planeDiv_eq hfx hgy]
    have h1 : deriv (fun x => f (x, p.2)) p.1 = _ := (hfx.hasFDerivAt.comp_hasDerivAt _ dx).deriv
    have h2 : deriv (fun y => -g (p.1, y)) p.2 = _ :=
      (hgy.hasFDerivAt.comp_hasDerivAt _ dy).neg.deriv
    rw [h1, h2, sub_neg_eq_add]
  apply ((setIntegral_congr_fun hD.measurableSet harea).symm.trans hgreen.symm).trans
  simp only [Pi.neg_apply, hline, intervalIntegral.integral_zero]

-- Green’s theorem requires the interior on the left: reverse the parametrization if necessary.
private theorem flux_zero_of_orbit {R D : Set Plane} {f g : Plane → ℝ} {γ : ℝ → Plane}
    {T : ℝ} (hR : IsOpen R) (hDR : D ⊆ R) (hb : IsBounded D) (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R) (hT : 0 < T)
    (hc : ContDiff ℝ 1 γ) (hp : Periodic γ T)
    (heq : ∀ {s t}, γ s = γ t → t - s ∈ AddSubgroup.zmultiples T)
    (hi : InjOn γ (Ico 0 T)) (him : γ '' Icc 0 T = range γ)
    (hfr : frontier D = range γ) (hr : ∀ t, γ t ∈ R) (hn : ∀ t, deriv γ t ≠ 0)
    (hd : ∀ t, HasDerivAt γ (f (γ t), g (γ t)) t)
    (hside : (∀ t ∈ Ioo 0 T, side (collar γ) D t) ∨
      (∀ t ∈ Ioo 0 T, side (fun p => collar γ (p.1, -p.2)) D t)) :
    (∫ p in D, planeDiv f g p) = 0 := by
  have hcl : γ 0 = γ T := by simpa using (hp 0).symm
  rcases hside with h | h
  · exact flux_vanishes hR hDR hb hD hf hg hT hc hcl hi (him.trans hfr.symm) hr hn h
      (fun t => by rw [(hd t).deriv]; ring)
  · let η (t : ℝ) := γ (T - t)
    have hh (t : ℝ) : HasDerivAt η (-(f (η t), g (η t))) t := (hd (T - t)).comp_const_sub T t
    have hder (t : ℝ) : deriv η t = -deriv γ (T - t) := by rw [(hh t).deriv, (hd _).deriv]
    have hη : InjOn η (Ico 0 T) := by
      have hpos : Fact (0 < T) := ⟨hT⟩
      intro s hs t ht he
      have hz := heq (show γ (T - s) = γ (T - t) from he)
      have hdiff : s - t ∈ AddSubgroup.zmultiples T := by
        simpa only [sub_sub_sub_cancel_left] using hz
      have hcirc : (s : AddCircle T) = (t : AddCircle T) := by
        apply sub_eq_zero.mp
        rw [← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
        exact hdiff
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := T)
        (by simpa using hs) (by simpa using ht)).mp hcirc
    have him' : η '' Icc 0 T = γ '' Icc 0 T := by
      ext x
      constructor <;> rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
      · exact ⟨T - t, ⟨by linarith, by linarith⟩, rfl⟩
      · exact ⟨T - t, ⟨by linarith, by linarith⟩, by simp [η]⟩
    refine flux_vanishes (γ := η) hR hDR hb hD hf hg hT (hc.comp (contDiff_const.sub contDiff_id))
      (by simpa [η] using hcl.symm) hη ((him'.trans him).trans hfr.symm)
      (fun t => hr _) (fun t => by rw [hder]; exact neg_ne_zero.mpr (hn _)) ?_ ?_
    · intro t ht
      obtain ⟨δ, hδ, hs⟩ := h (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨δ, hδ, fun ε hε => ?_⟩
      simpa [collar, rot, η, hder, neg_smul] using hs ε hε
    · intro t
      rw [(hh t).deriv]
      change -g (η t) * -f (η t) + f (η t) * -g (η t) = 0
      ring

/-- **Strict-sign Bendixson criterion.** Let $R$ be a simply connected open subset of the plane,
let $f, g$ be continuously differentiable on $R$, and suppose that $\partial_x f+\partial_y g$
is strictly positive throughout $R$ or strictly negative throughout $R$. Then the system
$x'=f(x, y)$, $y'=g(x, y)$ has no nonconstant periodic trajectory contained in $R$.

The roadmap attributes this case to [Jiří Lebl, *Notes on Diffy Qs*][leblDiffyQsV611],
§8.4, system (8.2), p. 374, and the discussion after Theorem 8.4.2, p. 376
(not read; unverified). -/
public theorem not_isPeriodicOrbit_of_strictSign_divergence {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) [hS : SimplyConnectedSpace R] {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f R) (hg : ContDiffOn ℝ 1 g R)
    (hs : let d := fun p : ℝ × ℝ => divergence
            (fun v : Fin 2 → ℝ => ![f (v 0, v 1), g (v 0, v 1)]) ![p.1, p.2]
          (∀ p ∈ R, 0 < d p) ∨ (∀ p ∈ R, d p < 0))
    (γ : ℝ → ℝ × ℝ) : ¬ IsPeriodicOrbit (fun p => (f p, g p)) R γ := by
  rintro ⟨hd, hr, hp, hn⟩
  let F (p : Plane) := (f p, g p)
  have hF : ContDiffOn ℝ 1 F R := hf.prodMk hg
  have hγ (t : ℝ) : HasDerivAt γ (F (γ t)) t := hd t
  have he (t : ℝ) : deriv γ t = F (γ t) := (hγ t).deriv
  have hc := hd.continuous
  have hc₁ : ContDiff ℝ 1 γ := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hγ t).differentiableAt, ?_⟩
    rw [funext he]
    exact continuous_iff_continuousAt.mpr fun t =>
      ((hF.continuousOn (γ t) (hr t)).continuousAt (hR.mem_nhds (hr t))).comp hc.continuousAt
  have hc₂ : ContDiff ℝ 2 γ := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨hc₁.differentiable one_ne_zero, by simp, ?_⟩
    rw [funext he]
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (hF.contDiffAt (hR.mem_nhds (hr t))).comp t hc₁.contDiffAt
  have hv (t : ℝ) : deriv γ t ≠ 0 := by
    intro h
    have h0 : F (γ t) = 0 := (he t).symm.trans h
    obtain ⟨u, hu⟩ := hn
    have hconst := trajectories_eq hR hF hγ (η := fun _ => γ t)
      (fun s => h0 ▸ hasDerivAt_const s (γ t)) hr (a := t) rfl
    exact hu ((congrFun hconst u).trans (congrFun hconst 0).symm)
  obtain ⟨T, hT, hper, hin⟩ := simple_period hR hF hγ hr hp hn
  obtain ⟨hi, him, D, V, hD, hV, hne, hb, hj, hu, hfd, hfv⟩ := orbit_regions hT hc hper hin
  have hDR := bounded_frontier_fills hb hR hS
    (fun p hp => by rw [hfd] at hp; obtain ⟨s, rfl⟩ := hp; exact hr s)
  have hcl : γ 0 = γ T := by simpa using (hper 0).symm
  have hside := global_side (a := 0) (b := T) (H := collar γ) hj fun t ht => by
    obtain ⟨e, he, hte⟩ := collar_chart hc₂ t (hv t)
    exact chart_sides hc hcl hi ht hD hV hj (hu.trans (congrArg compl him.symm))
      (hfd.trans him.symm) (hfv.trans him.symm) (fun s => him ▸ mem_range_self s)
      (fun s => by simp [collar]) e he hte
  have hz := flux_zero_of_orbit hR hDR hb hD hf hg hT hc₁ hper hin hi him hfd hr hv hγ hside
  have hclosure : closure D ⊆ R := by
    rw [closure_eq_self_union_frontier]
    exact union_subset hDR (hfd ▸ range_subset_iff.mpr hr)
  have hdiv : ContinuousOn (planeDiv f g) R := by
    apply (((hf.continuousOn_fderiv_of_isOpen hR le_rfl).clm_apply
      (continuousOn_const (c := ((1, 0) : Plane)))).add
      ((hg.continuousOn_fderiv_of_isOpen hR le_rfl).clm_apply
      (continuousOn_const (c := ((0, 1) : Plane))))).congr
    intro p hp
    exact planeDiv_eq ((hf.contDiffAt (hR.mem_nhds hp)).differentiableAt one_ne_zero)
      ((hg.contDiffAt (hR.mem_nhds hp)).differentiableAt one_ne_zero)
  have hint := ((hdiv.mono hclosure).integrableOn_compact (μ := volume)
    hb.isCompact_closure).mono_set subset_closure
  rcases hs with h | h
  · exact (integral_pos_on_open hD hne hint fun p hp => h p (hDR hp)).ne' hz
  · have hpos := integral_pos_on_open (q := fun p => -planeDiv f g p) hD hne hint.neg
      (fun p hp => neg_pos.mpr (h p (hDR hp)))
    rw [integral_neg, hz, neg_zero] at hpos
    exact (lt_irrefl _ hpos)

end MathlibExt.Analysis.ODE.PlanarFlowStability
