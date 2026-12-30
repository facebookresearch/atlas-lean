/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
import MathlibExt.Topology.Geometric.JordanCurve

/-!
# Ulam's flat-sections problem in dimension three

`MathlibExt.Geometry.ScottishBook68Wanted.ulamFlatSectionsConvex` proves convexity of a compact
topological three-ball whose planes through interior points cut its frontier in circles.
Jordan separation gives path-connected plane sections on each side of the frontier.
The change of argument along an interior path stays constant as its plane rotates around
the line through its endpoints, ruling out a gap between them.

Source: S. Ulam, Problem 68 of the Scottish Book. L. Montejano, "About a problem of Ulam
concerning flat sections of manifolds", Comment. Math. Helv. 65 (1990), 462–473.
-/

namespace MathlibExt.Geometry.ScottishBook68Wanted

open Set Metric Complex
open MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted
open MathlibExt.Topology.Geometric.JordanSchoenfliesWanted
open scoped unitInterval Real ComplexConjugate

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem closure_interior_eq_of_ball {K : Set E3} (hK : IsClosed K)
    (e : Metric.closedBall (0 : E3) 1 ≃ₜ K) : closure (interior K) = K := by
  let f : Metric.closedBall (0 : E3) 1 → E3 := fun x => e x
  let g : Metric.ball (0 : E3) 1 → E3 := fun x => f ⟨x, ball_subset_closedBall x.property⟩
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hg : Continuous g := hf.comp (continuous_subtype_val.subtype_mk _)
  have hgi : Function.Injective g := by
    intro x y h
    have h' : (⟨x, ball_subset_closedBall x.property⟩ : Metric.closedBall (0 : E3) 1) =
        ⟨y, ball_subset_closedBall y.property⟩ := e.injective (Subtype.ext h)
    exact Subtype.ext (congrArg (fun z : Metric.closedBall (0 : E3) 1 => (z : E3)) h')
  have : Nonempty (Metric.ball (0 : E3) 1) := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  let : ChartedSpace E3 (Metric.ball (0 : E3) 1) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hgOpen := invarianceOfDomain_chartedSpace (modelWithCornersSelf ℝ E3)
    (modelWithCornersSelf ℝ E3) (n := 3) (by simp) (by simp) g hg hgi
  have hgSub : range g ⊆ interior K := by
    apply interior_maximal (by rintro _ ⟨x, rfl⟩; exact (e _).property)
    simpa [image_univ] using hgOpen univ isOpen_univ
  apply Subset.antisymm (closure_minimal interior_subset hK)
  intro x hx
  obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
  have hD : DenseRange
      (fun z : Metric.ball (0 : E3) 1 => (⟨z, ball_subset_closedBall z.property⟩ :
        Metric.closedBall (0 : E3) 1)) := by
    intro z
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    have hIm : (Subtype.val '' range (fun w : Metric.ball (0 : E3) 1 =>
        (⟨w, ball_subset_closedBall w.property⟩ : Metric.closedBall (0 : E3) 1))) =
        Metric.ball (0 : E3) 1 := by
      rw [← range_comp]
      exact Subtype.range_val
    rw [hIm, closure_ball (0 : E3) one_ne_zero]
    exact z.property
  have h := mem_closure_image hf.continuousAt (hD y)
  rw [← range_comp] at h
  change f y ∈ closure (range g) at h
  have hfxy : f y = x := congrArg Subtype.val hy
  exact closure_mono hgSub (hfxy ▸ h)

private theorem angle_path_end_eq {A B : Set ℂ} (hAB : Disjoint A B)
    (hB : IsPathConnected B) (hbounded : Bornology.IsBounded Bᶜ)
    (h0 : (0 : ℂ) ∈ B) {x y : ℂ} (g₀ g₁ : Path x y)
    (hg₀ : ∀ t, g₀ t ∈ A) (hg₁ : ∀ t, g₁ t ∈ A)
    (f₀ f₁ : C(I, ℝ)) (hf₀ : f₀ 0 = 0) (hf₁ : f₁ 0 = 0)
    (hl₀ : ∀ t, (f₀ t : Real.Angle) = Complex.arg (g₀ t))
    (hl₁ : ∀ t, (f₁ t : Real.Angle) = Complex.arg (g₁ t)) :
    f₀ 1 = f₁ 1 := by
  -- Move the puncture along the exterior to a point left of both paths.
  obtain ⟨R, hR, hBR⟩ := hbounded.subset_ball_lt 0 (0 : ℂ)
  have hw : (-(R : ℂ)) ∈ B := by
    by_contra h
    have hm := mem_ball_zero_iff.mp (hBR h)
    simp [abs_of_pos hR] at hm
  obtain ⟨δ, hδ⟩ := hB.joinedIn 0 h0 _ hw
  let D (g : Path x y) (s : I × I) := g s.2 - δ s.1
  have hD (g : Path x y) (hg : ∀ t, g t ∈ A) (s : I × I) : D g s ≠ 0 :=
    sub_ne_zero.mpr (fun h => disjoint_left.mp hAB (hg s.2) (h.symm ▸ hδ s.1))
  have hDc (g : Path x y) : Continuous (D g) :=
    (g.continuous.comp continuous_snd).sub (δ.continuous.comp continuous_fst)
  have hargCont (g : Path x y) (hg : ∀ t, g t ∈ A) :
      Continuous (fun s => (Complex.arg (D g s) : Real.Angle)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_arg_coe_angle (hD g hg s)).comp (hDc g).continuousAt
  let H : C(I × I, Real.Angle) := ⟨fun s =>
      (Complex.arg (D g₀ s) : Real.Angle) - Complex.arg (D g₁ s),
    (hargCont g₀ hg₀).sub (hargCont g₁ hg₁)⟩
  have hstart (t : I) : H (0, t) = ((f₀ t - f₁ t : ℝ) : Real.Angle) := by
    change (Complex.arg (D g₀ (0, t)) : Real.Angle) -
      Complex.arg (D g₁ (0, t)) = _
    simp [D, Real.Angle.coe_sub, hl₀, hl₁]
  have hright (g : Path x y) (hg : ∀ t, g t ∈ A) (t : I) :
      0 < (D g (1, t)).re := by
    have hn := mem_ball_zero_iff.mp (hBR (fun h => disjoint_left.mp hAB (hg t) h))
    simp [D]
    linarith [Complex.abs_re_le_norm (g t), neg_abs_le (g t).re]
  have hfinalCont (g : Path x y) (hg : ∀ t, g t ∈ A) :
      Continuous (fun t => Complex.arg (D g (1, t))) := by
    let k : I → I × I := fun t => (1, t)
    have hk : Continuous k := continuous_const.prodMk continuous_id
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd : ContinuousAt (Complex.arg ∘ D g) (1, t) :=
      (Complex.continuousAt_arg (Or.inl (hright g hg t))).comp (hDc g).continuousAt
    have hkt : ContinuousAt k t := hk.continuousAt
    exact hd.comp hkt
  let F : C(I, ℝ) := ⟨fun t => Complex.arg (D g₀ (1, t)) - Complex.arg (D g₁ (1, t)),
    (hfinalCont g₀ hg₀).sub (hfinalCont g₁ hg₁)⟩
  let a : C(I, Real.Angle) := ⟨fun t => H (0, t),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let b : C(I, Real.Angle) := ⟨fun t => H (1, t),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hend₀ (s : I) : H (s, 0) = 0 := by
    change (Complex.arg (D g₀ (s, 0)) : Real.Angle) - Complex.arg (D g₁ (s, 0)) = 0
    simp [D]
  have hend₁ (s : I) : H (s, 1) = 0 := by
    change (Complex.arg (D g₀ (s, 1)) : Real.Angle) - Complex.arg (D g₁ (s, 1)) = 0
    simp [D]
  have hH : a.HomotopicRel b {0, 1} := by
    refine ⟨⟨⟨H, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
    intro s t ht
    rcases ht with ht | ht
    · change t = 0 at ht
      subst t
      exact (hend₀ s).trans (hend₀ 0).symm
    · change t = 1 at ht
      subst t
      exact (hend₁ s).trans (hend₁ 0).symm
  have cov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe _
  have ha0 : a 0 = ((0 : ℝ) : Real.Angle) := by simpa [a] using hend₀ 0
  have hb0 : b 0 = ((0 : ℝ) : Real.Angle) := by simpa [b] using hend₀ 1
  let L : C(I, ℝ) := ⟨fun t => f₀ t - f₁ t, f₀.continuous.sub f₁.continuous⟩
  have ha : L = cov.liftPath a 0 ha0 :=
    (cov.eq_liftPath_iff' ha0).mpr ⟨funext fun t => (hstart t).symm, by simp [L, hf₀, hf₁]⟩
  have hb : F = cov.liftPath b 0 hb0 := (cov.eq_liftPath_iff' hb0).mpr
    ⟨funext fun t => Real.Angle.coe_sub _ _, by simp [F, D]⟩
  have h := cov.liftPath_apply_one_eq_of_homotopicRel hH 0 ha0 hb0
  rw [← ha, ← hb] at h
  have hF : F 1 = 0 := by simp [F, D]
  change f₀ 1 - f₁ 1 = F 1 at h
  exact sub_eq_zero.mp (h.trans hF)

private theorem planar_regions {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hc : IsClosed K)
    {f : ℂ → X} {r : X → ℂ} (hf : Continuous f) (hr : Continuous r)
    (hleft : Function.LeftInverse r f)
    (hx : (f ⁻¹' interior K).Nonempty)
    (e : ↥(frontier K ∩ range f) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Bornology.IsBounded (f ⁻¹' K) ∧ IsPathConnected (f ⁻¹' interior K) ∧
      IsPathConnected (f ⁻¹' Kᶜ) := by
  let A := f ⁻¹' interior K
  let B := f ⁻¹' Kᶜ
  let C := f ⁻¹' frontier K
  have hA : IsOpen A := isOpen_interior.preimage hf
  have hB : IsOpen B := hc.isOpen_compl.preimage hf
  have hbd : Bornology.IsBounded (f ⁻¹' K) :=
    (hK.image hr).isBounded.subset (fun z hz => ⟨f z, hz, hleft z⟩)
  have hAb : Bornology.IsBounded A := hbd.subset (preimage_mono interior_subset)
  have hdis : Disjoint A B := disjoint_left.mpr (fun _ ha hb => hb (interior_subset ha))
  have hrC (z : ↥(frontier K ∩ range f)) : r z ∈ C := by
    rcases z.property.2 with ⟨w, hw⟩
    change f (r (z : X)) ∈ frontier K
    rw [← hw, hleft w, hw]
    exact z.property.1
  let e₁ : C ≃ₜ ↥(frontier K ∩ range f) :=
    { toFun := fun z => ⟨f z, z.property, mem_range_self _⟩
      invFun := fun z => ⟨r z, hrC z⟩
      left_inv := fun z => Subtype.ext (hleft z)
      right_inv := fun z => Subtype.ext (by
        rcases z.property.2 with ⟨w, hw⟩
        change f (r (z : X)) = (z : X)
        rw [← hw, hleft w])
      continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hr.comp continuous_subtype_val).subtype_mk hrC }
  let e₂ : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by simp)
  let j := e₂.trans (e.symm.trans e₁.symm)
  let g : Metric.sphere (0 : ℂ) 1 → ℂ := fun z => j z
  have hg : range g = C := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (j w).property,
      fun hz => ⟨j.symm ⟨z, hz⟩, congrArg Subtype.val (j.apply_symm_apply _)⟩⟩
  obtain ⟨U, V, hU, hV, hUc, hVc, _, hVu, _, hcover, _, _⟩ :=
    jordan_curve_separation g
      (continuous_subtype_val.comp j.continuous) (Subtype.val_injective.comp j.injective)
  have hpartition : U ∪ V = A ∪ B := by
    rw [hcover, hg]
    ext z
    simp only [A, B, C, mem_compl_iff, mem_preimage, mem_union, frontier, hc.closure_eq,
      mem_sdiff]
    tauto
  have hVB : V ⊆ B :=
    ((hVc.2.subset_or_subset hA hB hdis (hpartition ▸ subset_union_right)).resolve_left
      (fun h => hVu (hAb.subset h)))
  have hUA : U ⊆ A := by
    apply (hUc.2.subset_or_subset hA hB hdis (hpartition ▸ subset_union_left)).resolve_right
    intro hUB
    obtain ⟨z, hz⟩ := hx
    have hzUV : z ∈ U ∪ V := hpartition.symm ▸ (Or.inl hz : z ∈ A ∪ B)
    exact disjoint_left.mp hdis hz (hzUV.elim (hUB ·) (hVB ·))
  have heqA : A = U := by
    refine Subset.antisymm (fun z hz => ?_) hUA
    have hzUV : z ∈ U ∪ V := hpartition.symm ▸ (Or.inl hz : z ∈ A ∪ B)
    exact hzUV.elim id (fun hv => (disjoint_left.mp hdis hz (hVB hv)).elim)
  have heqB : B = V := by
    refine Subset.antisymm (fun z hz => ?_) hVB
    have hzUV : z ∈ U ∪ V := hpartition.symm ▸ (Or.inr hz : z ∈ A ∪ B)
    exact hzUV.elim (fun hu => (disjoint_left.mp hdis (hUA hu) hz).elim) id
  change Bornology.IsBounded (f ⁻¹' K) ∧ IsPathConnected A ∧ IsPathConnected B
  rw [heqA, heqB]
  exact ⟨hbd, hU.isConnected_iff_isPathConnected.mp hUc,
    hV.isConnected_iff_isPathConnected.mp hVc⟩

private theorem rotating_planes_no_gap {X : Type*} [TopologicalSpace X]
    {U K : Set X} (hU : IsOpen U) (hUK : U ⊆ K) {f : ℝ × ℂ → X}
    (hf : Continuous f) (hflip : ∀ z, f (Real.pi, z) = f (0, conj z))
    {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (haU : ∀ θ : ℝ, f (θ, (a : ℂ)) ∈ U) (hbU : ∀ θ : ℝ, f (θ, (b : ℂ)) ∈ U)
    (hzero : ∀ θ : ℝ, f (θ, 0) ∉ K)
    (hreg : ∀ θ, Bornology.IsBounded ((fun z => f (θ, z)) ⁻¹' K) ∧
      IsPathConnected ((fun z => f (θ, z)) ⁻¹' U) ∧
      IsPathConnected ((fun z => f (θ, z)) ⁻¹' Kᶜ)) : False := by
  let P (θ v : ℝ) : Prop := ∃ (g : Path (a : ℂ) (b : ℂ)) (l : C(I, ℝ)),
    (∀ t, f (θ, g t) ∈ U) ∧ l 0 = 0 ∧
      (∀ t, (l t : Real.Angle) = Complex.arg (g t)) ∧ l 1 = v
  have hex (θ : ℝ) : ∃ v, P θ v := by
    obtain ⟨g, hg⟩ := (hreg θ).2.1.joinedIn _ (haU θ) _ (hbU θ)
    have hn (t : I) : g t ≠ 0 := fun h => hzero θ (hUK (h ▸ hg t))
    let G : C(I, Real.Angle) := ⟨fun t => Complex.arg (g t),
      continuous_iff_continuousAt.mpr fun t =>
        (Complex.continuousAt_arg_coe_angle (hn t)).comp g.continuous.continuousAt⟩
    have hG : G 0 = ((0 : ℝ) : Real.Angle) := by
      change (Complex.arg (g 0) : Real.Angle) = _
      rw [g.source, Complex.arg_ofReal_of_nonneg ha.le]
    have cov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe _
    let l := cov.liftPath G 0 hG
    exact ⟨l 1, g, l, hg, cov.liftPath_zero _ _ _, fun t =>
      congrFun (cov.liftPath_lifts G 0 hG) t, rfl⟩
  have huniq {θ v w : ℝ} (hv : P θ v) (hw : P θ w) : v = w := by
    obtain ⟨g₀, l₀, h₀, hl₀, harg₀, rfl⟩ := hv
    obtain ⟨g₁, l₁, h₁, hl₁, harg₁, rfl⟩ := hw
    obtain ⟨hbd, _, hpc⟩ := hreg θ
    have hdis : Disjoint ((fun z => f (θ, z)) ⁻¹' U) ((fun z => f (θ, z)) ⁻¹' Kᶜ) :=
      disjoint_left.mpr (fun _ hz hn => hn (hUK hz))
    exact angle_path_end_eq hdis hpc
      (by simpa only [← preimage_compl, compl_compl] using hbd) (hzero θ)
      g₀ g₁ h₀ h₁ l₀ l₁ hl₀ hl₁ harg₀ harg₁
  have hopen (v : ℝ) : IsOpen {θ | P θ v} := by
    rw [isOpen_iff_mem_nhds]
    rintro θ ⟨g, l, hg, hstart, harg, hend⟩
    let W : Set (ℝ × I) := {p | f (p.1, g p.2) ∉ U}
    have hW : IsClosed W := by
      apply hU.isClosed_compl.preimage
      exact hf.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
    have hθ : θ ∈ (Prod.fst '' W)ᶜ := by
      rintro ⟨⟨_, t⟩, ht, rfl⟩
      exact ht (hg t)
    refine Filter.mem_of_superset ((isClosedMap_fst_of_compactSpace _ hW).isOpen_compl.mem_nhds
      hθ) ?_
    intro s hs
    exact ⟨g, l, fun t => Classical.byContradiction (fun ht => hs ⟨(s, t), ht, rfl⟩),
      hstart, harg, hend⟩
  obtain ⟨v, hv⟩ := hex 0
  have hclosed : IsClosed {θ | P θ v} := by
    rw [← isOpen_compl_iff]
    have heq : {θ | P θ v}ᶜ = ⋃ w : {w : ℝ // w ≠ v}, {θ | P θ w} := by
      ext θ
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      constructor
      · intro hn
        obtain ⟨w, hw⟩ := hex θ
        exact ⟨w, fun h => hn (h ▸ hw), hw⟩
      · rintro ⟨w, hne, hw⟩ hp
        exact hne (huniq hw hp)
    rw [heq]
    exact isOpen_iUnion fun w => hopen w
  have hall : {θ | P θ v} = univ := IsClopen.eq_univ ⟨hclosed, hopen v⟩ ⟨0, hv⟩
  have hπ : P Real.pi v := by
    change Real.pi ∈ {θ | P θ v}
    simp [hall]
  obtain ⟨g, l, hg, hstart, harg, hend⟩ := hv
  have hneg : P Real.pi (-v) := by
    let g' : Path (a : ℂ) (b : ℂ) :=
      (g.map Complex.continuous_conj).cast (by simp) (by simp)
    let l' : C(I, ℝ) := ⟨fun t => -l t, l.continuous.neg⟩
    refine ⟨g', l', ?_, by simp [l', hstart], ?_, by simp [l', hend]⟩
    · intro t
      change f (Real.pi, conj (g t)) ∈ U
      simpa only [hflip, conj_conj] using hg t
    · intro t
      change ((-l t : ℝ) : Real.Angle) = Complex.arg (conj (g t))
      rw [Real.Angle.coe_neg, harg, Complex.arg_conj_coe_angle]
  have hv₀ : v = 0 := by linarith [huniq hπ hneg]
  have h := harg 1
  rw [hend, hv₀, g.target, Complex.arg_ofReal_of_neg hb, Real.Angle.coe_zero] at h
  exact Real.Angle.pi_ne_zero h.symm

private abbrev SectionCondition (K : Set E3) : Prop :=
  ∀ (F : E3 →L[ℝ] ℝ) (c : ℝ), F ≠ 0 →
    (∃ x ∈ interior K, F x = c) →
    Nonempty (↥(frontier K ∩ {x | F x = c}) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

private theorem interior_combination_mem {K : Set E3} (hK : IsCompact K)
    (hsection : SectionCondition K) {x y : E3} (hx : x ∈ interior K) (hy : y ∈ interior K)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s = 1) :
    t • x + s • y ∈ K := by
  by_contra hp
  let p := t • x + s • y
  have ht₀ : 0 < t := by
    rcases ht.eq_or_lt with he | he
    · have hs₁ : s = 1 := by linarith
      exact (hp (by simpa [← he, hs₁] using interior_subset hy)).elim
    · exact he
  have hs₀ : 0 < s := by
    rcases hs.eq_or_lt with he | he
    · have ht₁ : t = 1 := by linarith
      exact (hp (by simpa [← he, ht₁] using interior_subset hx)).elim
    · exact he
  let d := x - y
  have hd : d ≠ 0 := by
    intro hd
    have he : x = y := sub_eq_zero.mp hd
    exact hp (by simpa [he, ← add_smul, hts] using interior_subset hy)
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let u := ‖d‖⁻¹ • d
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  let v : Fin 3 → E3 := fun _ => u
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have he : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [v, hu]
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he₀ : e 0 = u := he 0 rfl
  let f : ℝ × ℂ → E3 := fun q => p + e.repr.symm
    !₂[q.2.re, q.2.im * Real.cos q.1, q.2.im * Real.sin q.1]
  have hf : Continuous f := by
    refine continuous_const.add (e.repr.symm.continuous.comp ?_)
    fun_prop
  let r (θ : ℝ) (w : E3) : ℂ :=
    let z := e.repr (w - p)
    ⟨z 0, Real.cos θ * z 1 + Real.sin θ * z 2⟩
  have hr (θ : ℝ) : Continuous (r θ) := by
    apply Complex.equivRealProdCLM.toHomeomorph.isInducing.continuous_iff.mpr
    change Continuous (fun w : E3 =>
      ((e.repr (w - p)) 0, Real.cos θ * (e.repr (w - p)) 1 +
        Real.sin θ * (e.repr (w - p)) 2))
    fun_prop
  have hcoords (θ : ℝ) (z : ℂ) : e.repr (f (θ, z) - p) =
      !₂[z.re, z.im * Real.cos θ, z.im * Real.sin θ] := by
    simp [f]
  have hleft (θ : ℝ) : Function.LeftInverse (r θ) (fun z => f (θ, z)) := by
    intro z
    apply Complex.ext
    · simp [r, hcoords]
    · simp [r, hcoords]
      linear_combination z.im * (Real.sin_sq_add_cos_sq θ)
  have hreal (θ a : ℝ) : f (θ, (a : ℂ)) = p + a • u := by
    have he_repr : e.repr (a • u) = !₂[a, 0, 0] := by
      rw [← he₀, map_smul, e.repr_self]
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    simp [f, ← he_repr]
  let a := s * ‖d‖
  let b := -(t * ‖d‖)
  have ha : 0 < a := mul_pos hs₀ hn
  have hb : b < 0 := neg_neg_of_pos (mul_pos ht₀ hn)
  have hfa (θ : ℝ) : f (θ, (a : ℂ)) = x := by
    rw [hreal]
    simp only [a, u, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
    change t • x + s • y + s • (x - y) = x
    linear_combination (norm := module) hts • x
  have hfb (θ : ℝ) : f (θ, (b : ℂ)) = y := by
    rw [hreal]
    simp only [b, u, neg_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, neg_smul]
    change t • x + s • y + -(t • (x - y)) = y
    linear_combination (norm := module) hts • y
  have hf0 (θ : ℝ) : f (θ, 0) = p := by
    simpa using hreal θ 0
  have hflip (z : ℂ) : f (Real.pi, z) = f (0, conj z) := by
    simp [f, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  let N (θ : ℝ) : E3 →L[ℝ] ℝ :=
    ContinuousLinearMap.comp
      (Real.cos θ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) -
        Real.sin θ • EuclideanSpace.proj 1) e.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hN (θ : ℝ) (w : E3) : N θ w =
      Real.cos θ * (e.repr w) 2 - Real.sin θ * (e.repr w) 1 := by
    simp [N]
  have hnz (θ : ℝ) : N θ ≠ 0 := by
    intro h
    have hz := congrArg (fun L : E3 →L[ℝ] ℝ =>
      L (e.repr.symm !₂[0, -Real.sin θ, Real.cos θ])) h
    simp [hN] at hz
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hplane (θ : ℝ) : range (fun z => f (θ, z)) = {w | N θ w = N θ p} := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      change N θ (f (θ, z)) = N θ p
      apply sub_eq_zero.mp
      rw [← map_sub, hN, hcoords]
      simp
      ring
    · intro hw
      have h := sub_eq_zero.mpr (mem_ofPred.mp hw)
      rw [← map_sub, hN] at h
      refine ⟨r θ w, ?_⟩
      apply (sub_left_inj (a := p)).mp
      apply e.repr.injective
      rw [hcoords]
      let z := e.repr (w - p)
      change !₂[z 0, (Real.cos θ * z 1 + Real.sin θ * z 2) * Real.cos θ,
        (Real.cos θ * z 1 + Real.sin θ * z 2) * Real.sin θ] = z
      change Real.cos θ * z 2 - Real.sin θ * z 1 = 0 at h
      ext i
      fin_cases i
      · rfl
      · change (Real.cos θ * z 1 + Real.sin θ * z 2) * Real.cos θ = z 1
        linear_combination z 1 * (Real.sin_sq_add_cos_sq θ) + Real.sin θ * h
      · change (Real.cos θ * z 1 + Real.sin θ * z 2) * Real.sin θ = z 2
        linear_combination z 2 * (Real.sin_sq_add_cos_sq θ) - Real.cos θ * h
  refine rotating_planes_no_gap isOpen_interior interior_subset hf hflip ha hb
    (fun θ => hfa θ ▸ hx) (fun θ => hfb θ ▸ hy) (fun θ => hf0 θ ▸ hp) ?_
  intro θ
  have hnx : N θ x = N θ p := by
    have h : x ∈ range (fun z => f (θ, z)) := ⟨(a : ℂ), hfa θ⟩
    rw [hplane θ] at h
    exact h
  obtain ⟨j⟩ := hsection (N θ) (N θ p) (hnz θ) ⟨x, hx, hnx⟩
  rw [← hplane θ] at j
  exact planar_regions hK hK.isClosed (hf.comp (continuous_const.prodMk continuous_id))
    (hr θ) (hleft θ) ⟨(a : ℂ), by
      change f (θ, (a : ℂ)) ∈ interior K
      rwa [hfa θ]⟩ j

/--
**Ulam's flat-sections problem in dimension three.** Let $K \subseteq \mathbb{R}^3$ be a compact
set homeomorphic to the closed unit ball. Suppose that for every nonzero continuous linear
functional $F : \mathbb{R}^3 \to \mathbb{R}$ and every real $c$ such that the plane
$\{x : F(x) = c\}$ meets the interior of $K$, the intersection of this plane with the boundary
(frontier) of $K$ is homeomorphic to the unit circle. Then $K$ is convex.

Only planes meeting the interior of $K$ are constrained: a supporting plane can meet the
boundary in a single point, as the plane $\{x : x_1 = 1\}$ does for the closed unit ball, so
requiring a circle for every plane would make the hypothesis impossible. Allowing empty or
one-point sections for the other planes would still exclude convex bodies such as the cube,
whose face planes meet its boundary in a square.

Source: S. Ulam, Problem 68 of the Scottish Book, asking to prove that
a manifold whose every hyperplane section of its boundary is a sphere
is convex. Montejano gave a complete solution, settling the problem
affirmatively: L. Montejano, "About a problem of Ulam concerning flat
sections of manifolds", Comment. Math. Helv. 65 (1990), 462–473; see
also Montejano, "Three old problems from the Polish school of
mathematics", Bol. Soc. Mat. Mex. (3) 30 (2024).
-/
public theorem ulamFlatSectionsConvex :
    ∀ (K : Set (EuclideanSpace ℝ (Fin 3))),
      IsCompact K →
      Nonempty (K ≃ₜ Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      (∀ (F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c : ℝ), F ≠ 0 →
        (∃ x ∈ interior K, F x = c) →
        Nonempty (↥(frontier K ∩ {x | F x = c}) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
      Convex ℝ K
    := by
  intro K hK ⟨e⟩ hsection x hx y hy t s ht hs hts
  let C : Set (E3 × E3) := {z | t • z.1 + s • z.2 ∈ K}
  have hC : IsClosed C := by
    change IsClosed ((fun z : E3 × E3 => t • z.1 + s • z.2) ⁻¹' K)
    exact hK.isClosed.preimage (by fun_prop)
  have hsub : interior K ×ˢ interior K ⊆ C := fun z hz =>
    interior_combination_mem hK hsection hz.1 hz.2 ht hs hts
  have hxy : (x, y) ∈ closure (interior K ×ˢ interior K) := by
    rw [closure_prod_eq, closure_interior_eq_of_ball hK.isClosed e.symm]
    exact ⟨hx, hy⟩
  exact closure_minimal hsub hC hxy

end MathlibExt.Geometry.ScottishBook68Wanted
