/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
import MathlibExt.Algebra.Category.ModuleCat.TorLengthTransport
import MathlibExt.AlgebraicGeometry.Immersions
import MathlibExt.AlgebraicGeometry.Morphisms.FiberStalk

/-!
# Finite correspondences supported in an open target

Compare composition with the graph of an open immersion to composition with the identity
on the open. At matching points the stalks of both factors and the ambient scheme are
isomorphic, so the two intersection computations use the same Tor lengths.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

private theorem stalk_naturality {A B Z W : Scheme.{0}} (i : Z ⟶ A) (j : W ⟶ B)
    (u : A ⟶ B) (v : Z ⟶ W) (h : v ≫ j = i ≫ u)
    (x : Z) (y : W) (hy : v x = y) (a : A) (b : B)
    (ha : a = i x) (hb : b = j y) (hab : b = u a) :
    (eqToHom (congrArg B.presheaf.stalk hb) ≫ j.stalkMap y) ≫
        (eqToHom (congrArg W.presheaf.stalk hy.symm) ≫ v.stalkMap x) =
      (eqToHom (congrArg B.presheaf.stalk hab) ≫ u.stalkMap a) ≫
        (eqToHom (congrArg A.presheaf.stalk ha) ≫ i.stalkMap x) := by
  have cast (T : Scheme.{0}) {s t : T} (e : s = t) :
      (T.presheaf.stalkCongr (.of_eq e)).hom = eqToHom (congrArg T.presheaf.stalk e) := by
    subst t
    simp [TopCat.Presheaf.stalkCongr_hom]
  subst a b
  have sq := FiberStalk.stalkMap_square v i j u h.symm x y hy hab.symm
  rw [cast B hab, cast W hy.symm] at sq
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  exact sq.symm

private def ringIso {A B Z W : CommRingCat.{0}} (f : A ⟶ Z) (g : B ⟶ W)
    (e : A ≅ B) (r : Z ≅ W) (h : f ≫ r.hom = e.hom ≫ g) :
    ringModule f.hom ≅ (ModuleCat.restrictScalars e.commRingCatIsoToRingEquiv.toRingHom).obj
      (ringModule g.hom) := by
  let s : ringModule f.hom ≃ₗ[A] (ModuleCat.restrictScalars
      e.commRingCatIsoToRingEquiv.toRingHom).obj (ringModule g.hom) :=
    { r.commRingCatIsoToRingEquiv.toAddEquiv with
      map_smul' := fun a z ↦ by
        change Z at z
        change r.hom (f a * z) = g (e.hom a) * r.hom z
        rw [map_mul]
        exact congrArg (· * r.hom z) (ConcreteCategory.congr_hom h a) }
  exact s.toModuleIso

private theorem euler_pad {A Z W : Scheme.{0}} {i : Z ⟶ A} {j : W ⟶ A}
    {t : intersectionScheme i j} (d : LocalTorBounds i j t) (m : ℕ) (hm : d.bound ≤ m) :
    d.euler = ∑ n ∈ Finset.range m,
      (-1 : ℤ) ^ n *
        ((Module.length (intersectionRing i j t) (intersectionTor i j t n)).toNat : ℤ) := by
  apply Finset.sum_subset (Finset.range_mono hm)
  intro n _ hn
  have h := d.vanishes n (le_of_not_gt (mt Finset.mem_range.mpr hn))
  rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp h)]
  simp

/-- Local intersection Euler characteristics agree across compatible open immersions
of the ambient scheme and of both factors, at points with matching projections. -/
public theorem LocalTorBounds.euler_eq_of_open {A Z W A' Z' W' : Scheme.{0}}
    {i : Z ⟶ A} {j : W ⟶ A} {i' : Z' ⟶ A'} {j' : W' ⟶ A'}
    {t : intersectionScheme i j} {t' : intersectionScheme i' j'}
    (d : LocalTorBounds i j t) (d' : LocalTorBounds i' j' t')
    (u : A ⟶ A') (v : Z ⟶ Z') (w : W ⟶ W')
    [IsOpenImmersion u] [IsOpenImmersion v] [IsOpenImmersion w]
    (hi : v ≫ i' = i ≫ u) (hj : w ≫ j' = j ≫ u)
    (hx : v (pullback.fst i j t) = pullback.fst i' j' t')
    (hy : w (pullback.snd i j t) = pullback.snd i' j' t') : d.euler = d'.euler := by
  have hp : intersectionPoint i' j' t' = u (intersectionPoint i j t) := by
    unfold intersectionPoint
    rw [← hx, ← Scheme.Hom.comp_apply, hi, Scheme.Hom.comp_apply]
  let e := eqToIso (congrArg A'.presheaf.stalk hp) ≪≫ asIso (u.stalkMap (intersectionPoint i j t))
  let a := eqToIso (congrArg Z'.presheaf.stalk hx.symm) ≪≫ asIso (v.stalkMap (pullback.fst i j t))
  let b := eqToIso (congrArg W'.presheaf.stalk hy.symm) ≪≫ asIso (w.stalkMap (pullback.snd i j t))
  let F := ModuleCat.restrictScalars e.commRingCatIsoToRingEquiv.toRingHom
  let l : intersectionLeft i' j' t' ≅ F.obj (intersectionLeft i j t) := ringIso _ _ e a (by
    have sq := stalk_naturality i i' u v hi _ _ hx _ _ rfl rfl hp
    simp only [eqToHom_refl, Category.id_comp] at sq
    exact sq)
  let r : intersectionRight i' j' t' ≅ F.obj (intersectionRight i j t) := ringIso _ _ e b
    (stalk_naturality j j' u w hj _ _ hy _ _ (intersectionPointEq i j t)
      (intersectionPointEq i' j' t') hp)
  rw [euler_pad d _ (le_max_left d.bound d'.bound), euler_pad d' _ (le_max_right d.bound d'.bound)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h : Module.length (intersectionRing i' j' t') (intersectionTor i' j' t' n) =
      Module.length (intersectionRing i j t) (intersectionTor i j t n) :=
    ModuleCat.length_tor_of_ringEquiv e.commRingCatIsoToRingEquiv l r n
  rw [h]

-- Pulling back the first factor makes the induced square over the second factor cartesian.
private theorem compare_pullbacks {X X' Y Y' Z Z' : Scheme.{0}}
    {f : X ⟶ Z} {f' : X' ⟶ Z'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (p : IsPullback a f f' c) (q : b ≫ g' = g ≫ c) :
    ∃ m : pullback f g ⟶ pullback f' g', m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a ∧
      IsPullback m (pullback.snd f g) (pullback.snd f' g') b := by
  let m : pullback f g ⟶ pullback f' g' :=
    pullback.lift (pullback.fst f g ≫ a) (pullback.snd f g ≫ b)
      (by rw [Category.assoc, p.w, ← Category.assoc, pullback.condition, Category.assoc,
        Category.assoc, q])
  have hm : m ≫ pullback.fst f' g' = pullback.fst f g ≫ a := pullback.lift_fst ..
  refine ⟨m, hm, ?_⟩
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback f' g')
  rw [hm, q]
  exact (IsPullback.of_hasPullback f g).paste_horiz p

variable {k : Type} [Field k] {U X Y V : SmoothScheme k}

private abbrev p₁ (U X : SmoothScheme k) := pullback.fst U.scheme.hom X.scheme.hom
private abbrev p₂ (U X : SmoothScheme k) := pullback.snd U.scheme.hom X.scheme.hom

private def targetMap (U : SmoothScheme k) (j : X ⟶ Y) : productScheme U X ⟶ productScheme U Y :=
  pullback.lift (p₁ U X) (p₂ U X ≫ j.left) (by rw [Category.assoc, Over.w, pullback.condition])

private theorem targetMap_fst (j : X ⟶ Y) : targetMap U j ≫ p₁ U Y = p₁ U X :=
  pullback.lift_fst ..

private theorem targetMap_snd (j : X ⟶ Y) : targetMap U j ≫ p₂ U Y = p₂ U X ≫ j.left :=
  pullback.lift_snd ..

private theorem targetMap_pullback (j : X ⟶ Y) :
    IsPullback (targetMap U j) (p₂ U X) (p₂ U Y) j.left := by
  apply IsPullback.of_right _ (targetMap_snd j)
    (IsPullback.of_hasPullback U.scheme.hom Y.scheme.hom)
  rw [targetMap_fst, Over.w]
  exact IsPullback.of_hasPullback ..

private instance targetMap_open (j : X ⟶ Y) [IsOpenImmersion j.left] :
    IsOpenImmersion (targetMap U j) :=
  MorphismProperty.of_isPullback (targetMap_pullback j).flip
    (inferInstance : IsOpenImmersion j.left)

private theorem targetMap_range (j : X ⟶ Y) (x : productScheme U Y)
    (h : p₂ U Y x ∈ Set.range j.left) :
    x ∈ Set.range (targetMap U j) := by
  have hx : x ∈ Set.range (pullback.fst (p₂ U Y) j.left) := by
    rw [Scheme.Pullback.range_fst]
    exact h
  obtain ⟨t, rfl⟩ := hx
  refine ⟨(targetMap_pullback (U := U) j).isoPullback.inv t, ?_⟩
  have e := (targetMap_pullback (U := U) j).isoPullback_hom_fst
  exact congrArg (fun a : pullback (p₂ U Y) j.left ⟶ productScheme U Y ↦ a t)
    ((Iso.inv_comp_eq _).mpr e.symm)

private theorem in_image {Z W : Scheme.{0}} (f : Z ⟶ W) [IsFinite f] (x : Z) :
    closure {f x} ⊆ Set.range f :=
  closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _)) f.isClosedMap.isClosed_range

private theorem graph_range (f : U ⟶ X) (G : GraphGeometry f)
    (z : irreducibleComponents U.scheme.left) :
    ((G.image z).support : Set (productScheme U X)) ⊆ Set.range (graphMap f) := by
  have : IsClosedImmersion (graphMap f ≫ p₁ U X) := by
    rw [show graphMap f ≫ p₁ U X = 𝟙 _ from pullback.lift_fst ..]
    infer_instance
  have : IsClosedImmersion (graphMap f) := IsClosedImmersion.of_comp _ (p₁ U X)
  rw [G.image_eq]
  exact in_image _ _

private theorem graph_second (f : U ⟶ X) (G : GraphGeometry f)
    (z : irreducibleComponents U.scheme.left) (p : productScheme U X)
    (hp : p ∈ (G.image z).support) : p₂ U X p ∈ Set.range f.left := by
  obtain ⟨x, rfl⟩ := graph_range f G z hp
  refine ⟨x, ?_⟩
  exact congrArg (fun a : U.scheme.left ⟶ X.scheme.left ↦ a x)
    (show graphMap f ≫ p₂ U X = f.left from pullback.lift_snd ..).symm

-- Use the same integral presentation, now inside the open, with the same finite projection.
private theorem lift_generator (j : X ⟶ Y) [IsOpenImmersion j.left] (g : Generator U Y)
    (h : ∀ p ∈ g.support, p₂ U Y p ∈ Set.range j.left) :
    ∃ g' : Generator U X, targetMap U j '' (g'.support : Set (productScheme U X)) =
      (g.support : Set (productScheme U Y)) := by
  let p := g.presentation
  have hs : Set.range p.inclusion ⊆ Set.range (targetMap U j) := by
    rw [p.support_eq]
    exact fun x hx ↦ targetMap_range j x (h x hx)
  let m := IsOpenImmersion.lift (targetMap U j) p.inclusion hs
  have hm : m ≫ targetMap U j = p.inclusion := IsOpenImmersion.lift_fac ..
  have : IsClosedImmersion (m ≫ targetMap U j) := hm.symm ▸ p.closed
  have : IsClosedImmersion m := IsClosedImmersion.of_comp _ (targetMap U j)
  have hp : m ≫ p₁ U X = p.inclusion ≫ p₁ U Y := by rw [← hm, Category.assoc, targetMap_fst]
  let s : Closeds (productScheme U X) := ⟨Set.range m, m.isClosedEmbedding.isClosed_range⟩
  let a : SupportPresentation U X s :=
    { scheme := p.scheme
      inclusion := m
      finite := by rw [hp]; exact p.finite
      support_eq := rfl
      component := by rw [hp]; exact p.component }
  refine ⟨⟨s, ⟨a⟩⟩, ?_⟩
  change targetMap U j '' Set.range m = _
  rw [← Set.range_comp]
  change Set.range (m ≫ targetMap U j) = _
  rw [hm, p.support_eq]

private theorem graph_comparison (G : GraphSystem k) (j : X ⟶ Y) [IsOpenImmersion j.left]
    (z : irreducibleComponents X.scheme.left) :
    let g := (G.geometry X X (𝟙 X)).image z
    let h := (G.geometry X Y j).image z
    ∃ a : g.presentation.scheme ⟶ h.presentation.scheme, IsIso a ∧
      IsPullback a g.presentation.inclusion h.presentation.inclusion (targetMap X j) := by
  intro g h
  have hc : graphMap (𝟙 X) ≫ targetMap X j = graphMap j := by
    apply pullback.hom_ext
    · rw [Category.assoc, targetMap_fst]
      exact (pullback.lift_fst ..).trans (pullback.lift_fst ..).symm
    · rw [Category.assoc, targetMap_snd, ← Category.assoc]
      simp only [graphMap, p₂, pullback.lift_snd]
      exact Category.id_comp _
  obtain ⟨b, hb⟩ := lift_generator j h (graph_second j (G.geometry X Y j) z)
  have hr : (g.support : Set (productScheme X X)) = (b.support : Set (productScheme X X)) := by
    have eg : (g.support : Set (productScheme X X)) = _ := (G.geometry X X (𝟙 X)).image_eq z
    have eh : (h.support : Set (productScheme X Y)) = _ := (G.geometry X Y j).image_eq z
    rw [eg, (targetMap X j).isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    change targetMap X j ⁻¹' closure {(graphMap (𝟙 X) ≫ targetMap X j) z.2.1.genericPoint} = _
    rw [hc, ← eh, ← hb, Set.preimage_image_eq _ (targetMap X j).isOpenEmbedding.injective]
  have hr' : Set.range (g.presentation.inclusion ≫ targetMap X j) =
      Set.range h.presentation.inclusion := by
    change Set.range (targetMap X j ∘ g.presentation.inclusion) = _
    rw [Set.range_comp, g.presentation.support_eq, h.presentation.support_eq, hr, hb]
  have hcl : IsClosedImmersion (g.presentation.inclusion ≫ targetMap X j) :=
    IsClosedImmersion.of_isPreimmersion _
      (hr'.symm ▸ h.presentation.inclusion.isClosedEmbedding.isClosed_range)
  obtain ⟨e, he⟩ := IsClosedImmersion.exists_iso_hom_comp_eq_of_range_eq
    (g.presentation.inclusion ≫ targetMap X j) h.presentation.inclusion hr'
  exact ⟨e.hom, inferInstance, IsPullback.of_horiz_isIso_mono ⟨he⟩⟩

private abbrev t₁ (U X Y : SmoothScheme k) := pullback.fst (p₂ U X) (p₁ X Y)
private abbrev t₂ (U X Y : SmoothScheme k) := pullback.snd (p₂ U X) (p₁ X Y)

-- Both successive applications on the right pull back isomorphisms. The left factor
-- only pulls back an open immersion; this is why the local comparison is needed.
private theorem intersection_comparison {g : Generator U X} {h : Generator X X}
    {h' : Generator X Y} (j : X ⟶ Y) [IsOpenImmersion j.left]
    {a : h.presentation.scheme ⟶ h'.presentation.scheme} [IsIso a]
    (p : IsPullback a h.presentation.inclusion h'.presentation.inclusion (targetMap X j))
    (d : CompositionGeometry g h) (d' : CompositionGeometry g h') :
    ∃ m : compositionScheme g h ⟶ compositionScheme g h', IsIso m ∧
      m ≫ d'.projection.map = d.projection.map ≫ targetMap U j ∧
      ∀ (x : compositionScheme g h) (y : compositionScheme g h'), m x = y →
        ∀ (s : LocalTorBounds (leftInclusion g) (rightInclusion h) x)
          (s' : LocalTorBounds (leftInclusion g) (rightInclusion h') y), s.euler = s'.euler := by
  obtain ⟨u, hu, pu⟩ := compare_pullbacks (IsPullback.of_id_fst (f := p₂ U X))
    (show targetMap X j ≫ p₁ X Y = p₁ X X ≫ 𝟙 _ by rw [targetMap_fst, Category.comp_id])
  rw [Category.comp_id] at hu
  have ou : IsOpenImmersion u := MorphismProperty.of_isPullback pu.flip
    (inferInstance : IsOpenImmersion (targetMap X j))
  obtain ⟨v, _, pv⟩ := compare_pullbacks (IsPullback.of_id_fst (f := g.presentation.inclusion))
    (show u ≫ t₁ U X Y = t₁ U X X ≫ 𝟙 _ by rw [Category.comp_id, hu])
  have ov : IsOpenImmersion v := MorphismProperty.of_isPullback pv.flip ou
  obtain ⟨w, hw, pw⟩ := compare_pullbacks p pu.w
  have iw : IsIso w := by
    have pa : IsPullback w (pullback.fst h.presentation.inclusion (t₂ U X X))
        (pullback.fst h'.presentation.inclusion (t₂ U X Y)) a := by
      apply IsPullback.of_right _ hw (IsPullback.of_hasPullback _ _).flip
      rw [pw.w, p.w]
      exact (IsPullback.of_hasPullback _ _).flip.paste_horiz pu
    exact pa.isIso_fst_of_isIso
  obtain ⟨m, hm, pm⟩ := compare_pullbacks pv pw.w
  refine ⟨m, pm.isIso_fst_of_isIso, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc, targetMap_fst, d'.projection.fst_eq, d.projection.fst_eq,
        leftInclusion, rightInclusion, reassoc_of% hm, reassoc_of% pv.w, reassoc_of% hu]
    · simp only [Category.assoc, targetMap_snd, d'.projection.snd_eq,
        reassoc_of% d.projection.snd_eq, leftInclusion, rightInclusion,
        reassoc_of% pm.w, reassoc_of% pw.w, reassoc_of% pu.w]
  · rintro x _ rfl s s'
    exact s.euler_eq_of_open s' u v w pv.w pw.w
      (congrArg (fun f ↦ f x) hm.symm) (congrArg (fun f ↦ f x) pm.w.symm)

private theorem component_comparison {Z W : Scheme.{0}} (f : Z ⟶ W) [IsIso f] :
    ∃ e : irreducibleComponents Z ≃ irreducibleComponents W,
      ∀ z, f z.2.1.genericPoint = (e z).2.1.genericPoint := by
  have hs (y : W) : (f ⁻¹' {y}).Subsingleton := by
    intro a ha b hb
    exact f.homeomorph.injective ((show f a = y from ha).trans (show f b = y from hb).symm)
  let e := (irreducibleComponentsEquivOfIsPreirreducibleFiber f f.continuous f.isOpenMap
    (fun y ↦ (hs y).isPreirreducible) f.homeomorph.surjective).symm.toEquiv
  refine ⟨e, fun z ↦ ?_⟩
  have h := (z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ z.2)).image
    f.continuous
  change IsGenericPoint (f z.2.1.genericPoint) (closure (e z).val) at h
  have hc := isClosed_of_mem_irreducibleComponents _ (e z).2
  rw [hc.closure_eq] at h
  exact h.eq ((e z).2.1.isGenericPoint_genericPoint hc)

private theorem degree_comparison {Z W A B : Scheme.{0}} {m : Z ⟶ W} [IsIso m]
    {j : A ⟶ B} [IsOpenImmersion j] {a : Z ⟶ A} {b : W ⟶ B} (h : m ≫ b = a ≫ j)
    (x : Z) : a.residueDegree x = b.residueDegree (m x) := by
  have e := congrArg (fun f : Z ⟶ B ↦ f.residueDegree x) h
  simpa only [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks,
    one_mul, mul_one] using e.symm

-- Compare both cycles in the free group on subsets of the larger product. For the
-- identity the support already is closed and determines the generator, hence injectivity.
private abbrev supportMap {Z : Scheme.{0}} (a : productScheme U X ⟶ Z) :
    Cycles U X →+ (Set Z →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun g ↦ closure (a '' (g.support : Set (productScheme U X)))

private theorem supportMap_injective :
    Function.Injective (supportMap (U := U) (X := X) (𝟙 (productScheme U X))) := by
  apply Finsupp.mapDomain_injective
  rintro ⟨s, hs⟩ ⟨t, ht⟩ h
  change closure (id '' (s : Set (productScheme U X))) =
    closure (id '' (t : Set (productScheme U X))) at h
  rw [Set.image_id, Set.image_id, s.isClosed.closure_eq, t.isClosed.closure_eq] at h
  cases SetLike.coe_injective h
  rfl

private theorem supportMap_generator {Z : Scheme.{0}} (a : productScheme U X ⟶ Z)
    (g : Generator U X) : supportMap a (generatorCycle g) =
      Finsupp.single (closure (a '' (g.support : Set (productScheme U X)))) 1 :=
  Finsupp.mapDomain_single

private theorem supportMap_id (g : Generator U X) :
    supportMap (𝟙 (productScheme U X)) (generatorCycle g) =
      Finsupp.single (g.support : Set _) 1 := by
  rw [supportMap_generator]
  change Finsupp.single (closure (id '' (g.support : Set (productScheme U X)))) 1 = _
  rw [Set.image_id, g.support.isClosed.closure_eq]

private theorem compare_cycles {g : Generator U X} {h : Generator X X} {h' : Generator X Y}
    (j : X ⟶ Y) [IsOpenImmersion j.left] {a : h.presentation.scheme ⟶ h'.presentation.scheme}
    [IsIso a] (p : IsPullback a h.presentation.inclusion h'.presentation.inclusion (targetMap X j))
    (d : CompositionGeometry g h) (d' : CompositionGeometry g h') :
    supportMap (targetMap U j) d.cycle = supportMap (𝟙 (productScheme U Y)) d'.cycle := by
  obtain ⟨m, im, hm, ht⟩ := intersection_comparison j p d d'
  obtain ⟨e, he⟩ := component_comparison m
  let := d.noetherian
  let := d'.noetherian
  let : Finite (irreducibleComponents (compositionScheme g h)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let : Finite (irreducibleComponents (compositionScheme g h')) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents (compositionScheme g h))
  let := Fintype.ofFinite (irreducibleComponents (compositionScheme g h'))
  unfold CompositionGeometry.cycle
  rw [map_sum, map_sum]
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  rw [map_zsmul, map_zsmul, ht _ _ (he z) (d.tor z) (d'.tor (e z)),
    degree_comparison hm, he z, supportMap_generator, supportMap_id, d.image_eq, d'.image_eq]
  have eq : IsGenericPoint (targetMap U j (d.projection.map z.2.1.genericPoint))
      (closure (targetMap U j '' closure {d.projection.map z.2.1.genericPoint})) :=
    (show IsGenericPoint (d.projection.map z.2.1.genericPoint)
      (closure {d.projection.map z.2.1.genericPoint}) from rfl).image (targetMap U j).continuous
  have hp := congrArg (fun f : compositionScheme g h ⟶ productScheme U Y ↦ f z.2.1.genericPoint) hm
  change d'.projection.map (m z.2.1.genericPoint) = _ at hp
  rw [he] at hp
  rw [hp, show closure (targetMap U j '' closure {d.projection.map z.2.1.genericPoint}) = _
    from eq.symm]
  rfl

variable (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G]

private def post (a : Cycles U X) : Cycles X Y →+ Cycles U Y where
  toFun := composeCycles D a
  map_add' := CorrespondenceLaws.add_right (G := G) _ _ _ a
  map_zero' := by simp [composeCycles, Finsupp.sum]

private def pre (b : Cycles X Y) : Cycles U X →+ Cycles U Y where
  toFun a := composeCycles D a b
  map_add' a a' := CorrespondenceLaws.add_left (G := G) _ _ _ a a' b
  map_zero' := by simp [composeCycles]

omit [CorrespondenceLaws D G] in
private theorem compose_generators (g : Generator U X) (h : Generator X Y) :
    composeCycles D (generatorCycle g) (generatorCycle h) = (D.geometry U X Y g h).cycle := by
  simp [composeCycles, generatorCycle, Finsupp.sum_single_index]

/-- A finite correspondence generator whose second coordinate lies in an open subscheme
is obtained by composing a generator into that open with the graph of its inclusion. -/
public theorem generator_factors_open (j : X ⟶ Y) [IsOpenImmersion j.left] (g : Generator U Y)
    (h : ∀ p ∈ g.support, pullback.snd U.scheme.hom Y.scheme.hom p ∈ Set.range j.left) :
    ∃ b : Generator U X,
      composeCycles D (generatorCycle b) (graphCycle G j) = generatorCycle g := by
  obtain ⟨b, hb⟩ := lift_generator j g h
  refine ⟨b, supportMap_injective ?_⟩
  have aux : supportMap (targetMap U j) (generatorCycle b) =
      supportMap (𝟙 (productScheme U Y)) (generatorCycle g) := by
    rw [supportMap_generator, supportMap_id, hb, g.support.isClosed.closure_eq]
  rw [← aux]
  conv_rhs => rw [← CorrespondenceLaws.right_unit (D := D) (G := G) U X (generatorCycle b)]
  change supportMap _ (post D G (generatorCycle b) (graphCycle G j)) =
    supportMap _ (post D G (generatorCycle b) (graphCycle G (𝟙 X)))
  unfold graphCycle GraphGeometry.cycle
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  obtain ⟨a, ia, pa⟩ := graph_comparison G j z
  simp only [post, AddMonoidHom.coe_mk, ZeroHom.coe_mk, compose_generators]
  exact (compare_cycles j pa _ _).symm

-- The target map in the support test need not be the same as the source restriction.
private theorem support_composite {B : SmoothScheme k} (f : V ⟶ U) (j : B ⟶ Y)
    (z : irreducibleComponents V.scheme.left) (g : Generator U Y)
    (hg : ∀ p ∈ g.support, p₁ U Y p ∈ Set.range f.left → p₂ U Y p ∈ Set.range j.left)
    (d : CompositionGeometry ((G.geometry V U f).image z) g)
    (s : irreducibleComponents (compositionScheme ((G.geometry V U f).image z) g)) :
    ∀ p ∈ (d.image s).support, p₂ V Y p ∈ Set.range j.left := by
  intro p hp
  change p ∈ ((d.image s).support : Set (productScheme V Y)) at hp
  rw [d.image_eq] at hp
  obtain ⟨t, rfl⟩ := in_image d.projection.map _ hp
  let b := (G.geometry V U f).image z
  let l := pullback.fst (leftInclusion b) (rightInclusion g)
  let r := pullback.snd (leftInclusion b) (rightInclusion g)
  let x := pullback.fst b.presentation.inclusion (t₁ V U Y)
  let y := pullback.fst g.presentation.inclusion (t₂ V U Y)
  have hx : b.presentation.inclusion (x (l t)) ∈ b.support := by
    change b.presentation.inclusion (x (l t)) ∈ (b.support : Set (productScheme V U))
    rw [← b.presentation.support_eq]; exact Set.mem_range_self _
  have hy : g.presentation.inclusion (y (r t)) ∈ g.support := by
    change g.presentation.inclusion (y (r t)) ∈ (g.support : Set (productScheme U Y))
    rw [← g.presentation.support_eq]; exact Set.mem_range_self _
  have e : l ≫ x ≫ b.presentation.inclusion ≫ p₂ V U =
      r ≫ y ≫ g.presentation.inclusion ≫ p₁ U Y := by
    have hl : x ≫ b.presentation.inclusion = leftInclusion (Y := Y) b ≫ t₁ V U Y :=
      pullback.condition
    have hr : y ≫ g.presentation.inclusion = rightInclusion (U := V) g ≫ t₂ V U Y :=
      pullback.condition
    have hm : l ≫ leftInclusion b = r ≫ rightInclusion g := pullback.condition
    rw [← Category.assoc x, hl, ← Category.assoc y, hr, Category.assoc, Category.assoc,
      ← Category.assoc l, hm, Category.assoc, pullback.condition]
  have e' : d.projection.map ≫ p₂ V Y = r ≫ y ≫ g.presentation.inclusion ≫ p₂ U Y := by
    rw [d.projection.snd_eq, ← Category.assoc y, pullback.condition, Category.assoc]
    rfl
  have h := graph_second f (G.geometry V U f) z _ hx
  change (l ≫ x ≫ b.presentation.inclusion ≫ p₂ V U) t ∈ Set.range f.left at h
  rw [e] at h
  change (d.projection.map ≫ p₂ V Y) t ∈ Set.range j.left
  rw [e']
  exact hg _ hy h

/-- Restricting a generator along `f` factors through the graph of the open immersion `j`
if its second coordinate lies in that open wherever its first coordinate lies in `f`. -/
public theorem restrict_generator_factors_open (f : V ⟶ U) (j : X ⟶ Y)
    [IsOpenImmersion j.left] (g : Generator U Y)
    (h : ∀ p ∈ g.support, pullback.fst U.scheme.hom Y.scheme.hom p ∈ Set.range f.left →
      pullback.snd U.scheme.hom Y.scheme.hom p ∈ Set.range j.left) :
    ∃ b : Cycles V X, composeCycles D (graphCycle G f) (generatorCycle g) =
      composeCycles D b (graphCycle G j) := by
  let H := (pre (U := V) D G (graphCycle G j)).range
  suffices pre D G (generatorCycle g) (graphCycle G f) ∈ H by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.symm⟩
  unfold graphCycle GraphGeometry.cycle
  rw [map_sum]
  apply H.sum_mem
  intro z _
  change composeCycles D _ _ ∈ H
  rw [compose_generators]
  let d := D.geometry V U Y ((G.geometry V U f).image z) g
  unfold CompositionGeometry.cycle
  apply H.sum_mem
  intro s _
  apply H.zsmul_mem
  obtain ⟨b, hb⟩ := generator_factors_open D G j (d.image s) (support_composite G f j z g h d s)
  exact ⟨generatorCycle b, hb⟩

/-- An integral sum of generators restricts through an open target if, on every summand,
the second coordinate is in that open over the image of the restricting map. -/
public theorem restrict_sum_factors_open {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (f : V ⟶ U) (j : X ⟶ Y) [IsOpenImmersion j.left] (g : ι → Generator U Y)
    (h : ∀ i ∈ s, ∀ p ∈ (g i).support, pullback.fst U.scheme.hom Y.scheme.hom p ∈ Set.range f.left →
      pullback.snd U.scheme.hom Y.scheme.hom p ∈ Set.range j.left) :
    ∃ b : Cycles V X, composeCycles D (graphCycle G f) (∑ i ∈ s, m i • generatorCycle (g i)) =
      composeCycles D b (graphCycle G j) := by
  let H := (pre (U := V) D G (graphCycle G j)).range
  suffices post D G (graphCycle G f) (∑ i ∈ s, m i • generatorCycle (g i)) ∈ H by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.symm⟩
  rw [map_sum]
  apply H.sum_mem
  intro i hi
  rw [map_zsmul]
  apply H.zsmul_mem
  obtain ⟨b, hb⟩ := restrict_generator_factors_open D G f j (g i) (h i hi)
  exact ⟨b, hb.symm⟩

end MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
