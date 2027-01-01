/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Boundary
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.BoundaryEmbedding
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.StrongRetract
public import MathlibExt.Topology.Convenient.StdSimplexPrismMotion
public import MathlibExt.Topology.Homotopy.CofibrationImage
public import MathlibExt.Topology.Homotopy.RelativeHomotopyInverse

/-!
# Realized inclusions of simplicial sets and Hurewicz fibrations

Inclusions of simplicial sets realize to Hurewicz cofibrations, and those which realize to homotopy
equivalences have the left lifting property against the singular simplicial maps of all Hurewicz
fibrations.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Simplicial Opposite Topology MorphismProperty
open scoped unitInterval MonoidalCategory

namespace SSet

/-- Homotopy lifting with the interval as the first coordinate. -/
private lemma IsHurewicz.exists_lift {E Z W : TopCat.{u}} {q : E ⟶ Z} (hq : IsHurewicz q)
    (H : C(I × W, Z)) (g : C(W, E)) (h : ∀ w, H (0, w) = q (g w)) :
    ∃ L : C(I × W, E), (∀ w, L (0, w) = g w) ∧ ∀ z, q (L z) = H z := by
  let H' : W ⊗ TopCat.I ⟶ Z := TopCat.ofHom (H.comp ⟨fun z => (TopCat.I.homeomorph.{u} z.2, z.1),
    (TopCat.I.homeomorph.{u}.continuous.comp continuous_snd).prodMk continuous_fst⟩)
  have := hq W
  have sq : CommSq (TopCat.ofHom g) TopCat.ι₀ q H' :=
    ⟨ConcreteCategory.hom_ext _ _ fun w => (by
      change q (g w) = H (TopCat.I.homeomorph.{u} 0, w)
      rw [TopCat.I.homeomorph_zero, h])⟩
  refine ⟨sq.lift.hom.comp ⟨fun z => (z.2, TopCat.I.homeomorph.{u}.symm z.1),
    continuous_snd.prodMk (TopCat.I.homeomorph.{u}.symm.continuous.comp continuous_fst)⟩,
    fun w => ConcreteCategory.congr_hom sq.fac_left w, fun z => ?_⟩
  refine (ConcreteCategory.congr_hom sq.fac_right (z.2, TopCat.I.homeomorph.{u}.symm z.1)).trans ?_
  change H (TopCat.I.homeomorph.{u} (TopCat.I.homeomorph.{u}.symm z.1), z.2) = H z
  rw [Homeomorph.apply_symm_apply]

variable {E Z : TopCat.{u}} (q : E ⟶ Z)

/-- Points of `E` with a path in `Z` starting at their image. -/
private abbrev PathData : TopCat.{u} := TopCat.of {p : E × C(I, Z) // p.2 0 = q p.1}

/-- A path in `E` gives its starting point and its projection. -/
private def pathMap : TopCat.of C(I, E) ⟶ PathData q :=
  TopCat.ofHom ⟨fun γ => ⟨(γ 0, q.hom.comp γ), rfl⟩, Continuous.subtype_mk
    ((continuous_eval_const (0 : I)).prodMk (ContinuousMap.continuous_postcomp q.hom)) _⟩

/-- Extending a lift from the bottom and the sides of a prism over a simplex. -/
private theorem exists_prism_lift (hq : IsHurewicz q) {n : ℕ} {A X : Type u} [TopologicalSpace A]
    [TopologicalSpace X] (β : C(A, X))
    (hβ : IsClosedEmbedding β) (τ : X ≃ₜ Prism.K n)
    (hr : Set.range β = {x | ∃ j, (τ x).weights j = 0})
    (g : C(X, E)) (h : C(I × X, Z)) (k : C(I × A, E))
    (h0 : ∀ x, h (0, x) = q (g x)) (k0 : ∀ a, k (0, a) = g (β a))
    (hk : ∀ t a, q (k (t, a)) = h (t, β a)) :
    ∃ L : C(I × X, E), (∀ x, L (0, x) = g x) ∧ (∀ t a, L (t, β a) = k (t, a)) ∧
      ∀ z, q (L z) = h z := by
  classical
  obtain ⟨mv, ψ, hψ, hψ0, hJ'⟩ := Prism.exists_motion τ
  let ρ : I × X → I × X := fun y => mv (0, y)
  have hρ : Continuous ρ := mv.continuous.comp (continuous_const.prodMk continuous_id)
  have hr' (x : X) : x ∈ Set.range β ↔ ∃ j, (τ x).weights j = 0 := by rw [hr]; rfl
  have hJ (y) : (ρ y).1 = 0 ∨ (ρ y).2 ∈ Set.range β := (hJ' y).imp id (hr' _).mpr
  have hfix (y : I × X) (hy : y.1 = 0 ∨ y.2 ∈ Set.range β) : ψ y = 0 :=
    hψ0 y (hy.imp id (hr' _).mp)
  have hρfix (y : I × X) (hy : y.1 = 0 ∨ y.2 ∈ Set.range β) : ρ y = y := by
    have := hψ y
    rwa [hfix y hy] at this
  -- The prescribed lift on the bottom and the sides.
  let G : {y : I × X // y.2 ∈ Set.range β} → E := fun y =>
    k (y.1.1, hβ.isEmbedding.toHomeomorph.symm ⟨y.1.2, y.2⟩)
  have hG : Continuous G := k.continuous.comp (((continuous_fst.comp continuous_subtype_val)).prodMk
    (hβ.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
  have hGβ (t : I) (a : A) : G ⟨(t, β a), a, rfl⟩ = k (t, a) := by
    change k (t, _) = _
    congr 2
    exact hβ.isEmbedding.toHomeomorph.symm_apply_apply a
  let m : I × X → E := fun y => if h : (ρ y).2 ∈ Set.range β then G ⟨ρ y, h⟩ else g (ρ y).2
  have m_side (y) (h : (ρ y).2 ∈ Set.range β) : m y = G ⟨ρ y, h⟩ := dite_eq_left h
  have m_bot (y) (h : (ρ y).1 = 0) : m y = g (ρ y).2 := by
    by_cases h' : (ρ y).2 ∈ Set.range β
    · rw [m_side y h']
      obtain ⟨a, ha⟩ := h'
      have : (⟨ρ y, ⟨a, ha⟩⟩ : {y : I × X // y.2 ∈ Set.range β}) = ⟨(0, β a), a, rfl⟩ :=
        Subtype.ext (Prod.ext h ha.symm)
      rw [this, hGβ, k0, ha]
    · exact dite_eq_right h'
  have hm : Continuous m := by
    have c1 : IsClosed {y | (ρ y).1 = 0} :=
      isClosed_singleton.preimage (continuous_fst.comp hρ)
    have c2 : IsClosed {y | (ρ y).2 ∈ Set.range β} :=
      hβ.isClosed_range.preimage (continuous_snd.comp hρ)
    rw [← continuousOn_univ, ← show {y | (ρ y).1 = 0} ∪ {y | (ρ y).2 ∈ Set.range β} = Set.univ from
      Set.eq_univ_of_forall hJ]
    refine ContinuousOn.union_of_isClosed ?_ ?_ c1 c2
    · exact (g.continuous.comp (continuous_snd.comp hρ)).continuousOn.congr m_bot
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hG.comp ((hρ.comp continuous_subtype_val).subtype_mk
        (p := fun y : I × X => y.2 ∈ Set.range β) fun y => y.2)).congr fun y => ?_
      exact (m_side y.1 y.2).symm
  have hqm (y) : q (m y) = h (ρ y) := by
    rcases hJ y with h' | ⟨a, ha⟩
    · rw [m_bot y h', ← h0]
      exact congrArg h (Prod.ext h'.symm rfl)
    · rw [m_side y ⟨a, ha⟩]
      have : (⟨ρ y, ⟨a, ha⟩⟩ : {y : I × X // y.2 ∈ Set.range β}) = ⟨((ρ y).1, β a), a, rfl⟩ :=
        Subtype.ext (Prod.ext rfl ha.symm)
      rw [this, hGβ, hk]
      exact congrArg h (Prod.ext rfl ha)
  obtain ⟨L, L0, hL⟩ := hq.exists_lift (W := TopCat.of (I × X)) (h.comp mv) ⟨m, hm⟩
    (fun y => (hqm y).symm)
  refine ⟨L.comp ⟨fun y => (ψ y, y),
    ψ.continuous.prodMk continuous_id⟩, fun x => ?_, fun t a => ?_,
    fun z => ?_⟩
  · change L (ψ (0, x), (0, x)) = g x
    rw [hfix _ (Or.inl rfl), L0]
    exact (m_bot (0, x) (by rw [hρfix _ (Or.inl rfl)])).trans (by rw [hρfix _ (Or.inl rfl)])
  · have h1 : ((t, β a) : I × X).2 ∈ Set.range β := ⟨a, rfl⟩
    change L (ψ (t, β a), (t, β a)) = _
    rw [hfix _ (Or.inr h1), L0]
    have h2 := hρfix (t, β a) (Or.inr h1)
    refine (m_side (t, β a) (by rw [h2]; exact h1)).trans (.trans ?_ (hGβ t a))
    congr 1
    exact Subtype.ext h2
  · change q (L (ψ z, z)) = h z
    rw [hL]
    exact congrArg h (hψ z)

/-- The image of the realized boundary of a simplex consists of the points with a vanishing
barycentric coordinate. -/
private lemma range_toTop_map_boundary (n : ℕ) :
    Set.range (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ _)) =
      {z | ∃ j, (⦋n⦌.toTopHomeo z).weights j = 0} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain _ | n := n
    · exact isEmptyElim y
    · obtain ⟨j, x, rfl⟩ := exists_toTop_map_boundaryι_eq y
      refine ⟨j, ?_⟩
      rw [← toTop.map_comp_apply, boundary.ι_ι, ← barycentricCoord_apply]
      exact barycentricCoord_δ_self j x
  · rintro ⟨j, hj⟩
    have := mem_realizedBoundary_of_zeroCoord.{u} n (⦋n⦌.toTopHomeo z) j hj
    rwa [Homeomorph.symm_apply_apply] at this

/-- Boundary inclusions lift against the path map of a Hurewicz fibration. -/
private theorem boundary_lifts_pathMap (hq : IsHurewicz q) (n : ℕ) :
    HasLiftingProperty (toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ _)) (pathMap q) := by
  constructor
  intro top bot sq
  let β := toTop.map (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ _)
  have hsq (z) : pathMap q (top z) = bot (β z) := ConcreteCategory.congr_hom sq.w z
  let g : C(toTop.obj (Δ[n] : SSet.{u}), E) :=
    ⟨fun x => (bot x).1.1, continuous_fst.comp (continuous_subtype_val.comp bot.hom.continuous)⟩
  let pz : C(toTop.obj (Δ[n] : SSet.{u}), C(I, Z)) :=
    ⟨fun x => (bot x).1.2, continuous_snd.comp (continuous_subtype_val.comp bot.hom.continuous)⟩
  let h : C(I × toTop.obj (Δ[n] : SSet.{u}), Z) := pz.uncurry.comp .prodSwap
  let k : C(I × toTop.obj (∂Δ[n] : SSet.{u}), E) := top.hom.uncurry.comp .prodSwap
  obtain ⟨L, L0, Lk, Lh⟩ := exists_prism_lift q hq β.hom (isClosedEmbedding_toTop_map_boundary n)
    ⦋n⦌.toTopHomeo (range_toTop_map_boundary n) g h k (fun x => (bot x).2)
    (fun z => congrArg (fun p => p.1.1) (hsq z)) (fun t z => congrArg (fun p => p.1.2 t) (hsq z))
  refine ⟨⟨⟨TopCat.ofHom (L.comp .prodSwap).curry, ?_, ?_⟩⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun z => ContinuousMap.ext fun t => ?_
    exact Lk t z
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)
    · exact L0 x
    · exact ContinuousMap.ext fun t => Lh (t, x)

/-- Inclusions of simplicial sets lift against the path map of a Hurewicz fibration. -/
private theorem mono_lifts_pathMap (hq : IsHurewicz q) {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    HasLiftingProperty (toTop.map j) (pathMap q) := by
  rw [sSetTopAdj.hasLiftingProperty_iff]
  have : (monomorphisms SSet.{u}).rlp (TopCat.toSSet.map (pathMap q)) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (sSetTopAdj.hasLiftingProperty_iff _ _).mp (boundary_lifts_pathMap q hq n)
  exact this _ ‹Mono j›

/-- The map to a point is a Hurewicz fibration. -/
private lemma isHurewicz_toPoint (Y : TopCat.{u}) :
    IsHurewicz (TopCat.ofHom (ContinuousMap.const Y PUnit.unit) : Y ⟶ TopCat.of PUnit.{u + 1}) := by
  intro W
  constructor
  intro f g sq
  exact ⟨⟨⟨TopCat.ofHom ⟨fun z => f z.1, f.hom.continuous.comp continuous_fst⟩, rfl, rfl⟩⟩⟩

/-- The realization of a monomorphism of simplicial sets is a Hurewicz cofibration. -/
theorem isHurewiczCofibration_of_mono {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    (toTop.map j).hom.IsHurewiczCofibration := by
  intro Y _ f h h0
  let q : TopCat.of Y ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (.const Y PUnit.unit)
  have := mono_lifts_pathMap q (isHurewicz_toPoint (TopCat.of Y)) j
  let top : toTop.obj A ⟶ TopCat.of C(I, Y) := TopCat.ofHom (h.comp .prodSwap).curry
  let bot : toTop.obj B ⟶ PathData q :=
    TopCat.ofHom ⟨fun b => ⟨(f b, .const _ PUnit.unit), rfl⟩,
      Continuous.subtype_mk (f.continuous.prodMk continuous_const) _⟩
  have w (a) : pathMap q (top a) = bot (toTop.map j a) :=
    Subtype.ext (Prod.ext (h0 a) (ContinuousMap.ext fun _ => rfl))
  have sq : CommSq top (toTop.map j) (pathMap q) bot := ⟨ConcreteCategory.hom_ext _ _ w⟩
  refine ⟨sq.lift.hom.uncurry.comp .prodSwap, fun b => ?_, fun t a => ?_⟩
  · exact congrArg (fun p => p.1.1) (ConcreteCategory.congr_hom sq.fac_right b)
  · exact DFunLike.congr_fun (ConcreteCategory.congr_hom sq.fac_left a) t

/-- **Inclusions realizing to homotopy equivalences.** A monomorphism of simplicial sets whose
realization is a homotopy equivalence has the left lifting property against the singular simplicial
map of every Hurewicz fibration. -/
theorem llp_of_mono_of_homotopyEquiv {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (F : ContinuousMap.HomotopyEquiv (toTop.obj A) (toTop.obj B))
    (hF : F.toFun = (toTop.map j).hom) : hurewiczSing.llp j := by
  rw [llp_hurewiczSing_iff]
  intro E Z q hq
  obtain ⟨hemb, hep⟩ := ContinuousMap.IsHurewiczCofibration.iff_range.mp
    (isHurewiczCofibration_of_mono j)
  let e := hemb.toHomeomorph
  let S := Set.range (toTop.map j).hom
  obtain ⟨r, hr, ⟨D⟩⟩ := hep.exists_deformationRetraction (e.symm.toHomotopyEquiv.trans F) (by
    refine ContinuousMap.ext fun y => ?_
    change F.toFun (e.symm y) = y.1
    rw [hF]
    exact congrArg Subtype.val (e.apply_symm_apply y))
  constructor
  intro a v sq
  have hsq (x) : q (a x) = v (toTop.map j x) := ConcreteCategory.congr_hom sq.w x
  have := mono_lifts_pathMap q hq j
  let path : C(toTop.obj B, C(I, Z)) := ContinuousMap.curry
    ⟨fun p => v (D (unitInterval.symm p.2, p.1)), v.hom.continuous.comp (D.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))⟩
  have hpath (b) (t) : path b t = v (D (unitInterval.symm t, b)) := rfl
  have start (b) : path b 0 = q (a (e.symm (r b))) := by
    rw [hpath, unitInterval.symm_zero, hsq]
    refine congrArg v ((D.apply_one b).trans ?_)
    exact (congrArg Subtype.val (e.apply_symm_apply (r b))).symm
  let bot : toTop.obj B ⟶ PathData q :=
    TopCat.ofHom ⟨fun b => ⟨(a (e.symm (r b)), path b), start b⟩,
      Continuous.subtype_mk ((a.hom.continuous.comp (e.symm.continuous.comp r.continuous)).prodMk
        path.continuous) _⟩
  let top : toTop.obj A ⟶ TopCat.of C(I, E) :=
    TopCat.ofHom ⟨fun x => .const I (a x), ContinuousMap.continuous_const'.comp a.hom.continuous⟩
  have hin (x) : toTop.map j x ∈ S := ⟨x, rfl⟩
  have hx (x) : e.symm (r (toTop.map j x)) = x := by
    rw [hr ⟨_, hin x⟩]
    exact e.symm_apply_apply x
  have sq' : CommSq top (toTop.map j) (pathMap q) bot := by
    refine ⟨ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (congrArg a (hx x)).symm
    · refine ContinuousMap.ext fun t => ?_
      change q (a x) = path (toTop.map j x) t
      rw [hpath, hsq]
      exact congrArg v (D.prop _ _ (hin x)).symm
  have L0 (x) : sq'.lift (toTop.map j x) = top x := ConcreteCategory.congr_hom sq'.fac_left x
  have L1 (b) : pathMap q (sq'.lift b) = bot b := ConcreteCategory.congr_hom sq'.fac_right b
  refine ⟨⟨⟨TopCat.ofHom ⟨fun b => sq'.lift b 1,
    (continuous_eval_const (1 : I)).comp sq'.lift.hom.continuous⟩, ?_, ?_⟩⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun γ : C(I, E) => γ 1) (L0 x)
  · refine ConcreteCategory.hom_ext _ _ fun b => ?_
    refine (congrArg (fun p => p.1.2 1) (L1 b)).trans ?_
    change path b 1 = v b
    rw [hpath, unitInterval.symm_one]
    exact congrArg v (D.apply_zero b)

end SSet
