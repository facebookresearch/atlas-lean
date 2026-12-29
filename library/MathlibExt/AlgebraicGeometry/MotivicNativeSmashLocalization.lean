/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCanonicalPowerModels
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Basic
import MathlibExt.AlgebraicGeometry.SimplicialWeakCobase
import MathlibExt.AlgebraicTopology.Quasicategory.EquivalenceHomotopy
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.BoundaryEmbedding
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.CylinderHomotopy
import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationProduct.ProductMaps
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexFirstContraction
import MathlibExt.CategoryTheory.Monoidal.Closed.CoefficientShuffle
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws

/-!
# Smash products in the motivic homotopy category

Over a perfect field, smashing on the right with any pointed motivic space and then
localizing sends motivic weak equivalences to isomorphisms. This is a result of Morel and
Voevodsky, formalized here.

## References

* F. Morel and V. Voevodsky, *𝔸¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace RealPoint

open Topology CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
attribute [local instance] SSet.preservesFiniteLimits_toTop_comp_forget
variable {X Y Z : SSet.{1}}

lemma covers (p : SSet.toTop.obj X) :
    ∃ (n : ℕ) (f : Δ[n] ⟶ X) (q : SSet.toTop.obj (Δ[n] : SSet.{1})), SSet.toTop.map f q = p := by
  obtain ⟨j, t, h⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (SSet.toTop ⋙ forget TopCat)
      (Functor.Elements.isColimitUliftYonedaCocone.{1} X)) p
  exact ⟨j.unop.obj.unop.len, uliftYonedaEquiv.{1}.symm j.unop.val, t, h⟩

theorem chartClosed (S : Set (SSet.toTop.obj X))
    (h : ∀ (n : ℕ) (f : Δ[n] ⟶ X), IsClosed (SSet.toTop.map f ⁻¹' S)) : IsClosed S := by
  apply (TopCat.isClosed_iff_of_isColimit _
    (isColimitOfPreserves SSet.toTop (Functor.Elements.isColimitUliftYonedaCocone.{1} X)) S).mpr
  intro j
  exact h j.unop.obj.unop.len (uliftYonedaEquiv.{1}.symm j.unop.val)

lemma finiteCompact (X : SSet.{1}) [X.Finite] : CompactSpace (SSet.toTop.obj X) := by
  let occ (s : X.N) := Set.range (SSet.toTop.map (SSet.yonedaEquiv.symm s.simplex))
  have h : Set.univ = ⋃ s, occ s := by
    refine Set.eq_univ_of_forall (s := ⋃ s, occ s) ?_ |>.symm
    intro p
    obtain ⟨n, f, q, rfl⟩ := covers p
    obtain ⟨m, g, _, y, he⟩ := X.exists_nonDegenerate (SSet.yonedaEquiv f)
    have hh : f = SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm y.1 := by
      rw [SSet.yonedaEquiv_symm_naturality_left, ← he, Equiv.symm_apply_apply]
    rw [hh, Functor.map_comp]
    exact Set.mem_iUnion.mpr ⟨SSet.N.mk y.1 y.2, SSet.toTop.map (SSet.stdSimplex.map g) q, rfl⟩
  constructor
  rw [h]
  apply isCompact_iUnion
  intro s
  exact isCompact_range (SSet.toTop.map (SSet.yonedaEquiv.symm s.simplex)).hom.continuous

lemma preimage_real (f : X ⟶ Z) (g : Y ⟶ Z) (C : Set (SSet.toTop.obj X)) :
    SSet.toTop.map g ⁻¹' (SSet.toTop.map f '' C) =
      SSet.toTop.map (pullback.snd f g) '' (SSet.toTop.map (pullback.fst f g) ⁻¹' C) := by
  have h := (Types.isPullback_iff _ _ _ _).mp ((IsPullback.of_hasPullback f g).map
    (SSet.toTop ⋙ forget TopCat))
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨w, h₁, h₂⟩ := h.2.2 x y e
    exact ⟨w, show SSet.toTop.map (pullback.fst f g) w ∈ C from
      (show SSet.toTop.map (pullback.fst f g) w = x from h₁).symm ▸ hx, h₂⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, ConcreteCategory.congr_hom h.1 w⟩

lemma closedReal (f : X ⟶ Z) (hp : ∀ (n : ℕ) (g : Δ[n] ⟶ Z), (pullback f g).Finite) :
    IsClosedMap (SSet.toTop.map f) := by
  intro C hC
  apply chartClosed
  intro n g
  have := hp n g
  have := finiteCompact (pullback f g)
  rw [preimage_real]
  exact ((hC.preimage (SSet.toTop.map (pullback.fst f g)).hom.continuous).isCompact.image
    (SSet.toTop.map (pullback.snd f g)).hom.continuous).isClosed

lemma realInj (f : X ⟶ Y) [Mono f] : Function.Injective (SSet.toTop.map f) :=
  (mono_iff_injective ((SSet.toTop ⋙ forget TopCat).map f)).mp (by infer_instance)

lemma embedding (f : X ⟶ Y) [Mono f] : IsClosedEmbedding (SSet.toTop.map f) := by
  have h := closedReal f (fun _ g => SSet.finite_of_mono (pullback.snd f g))
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (SSet.toTop.map f).hom.continuous (realInj f) h

lemma realT1 (X : SSet.{1}) : T1Space (SSet.toTop.obj X) := by
  constructor
  intro p
  obtain ⟨n, f, x, rfl⟩ := covers p
  rw [← Set.image_singleton]
  exact closedReal f (fun _ _ => inferInstance) _ isClosed_singleton

lemma finite_sub (X : SSet.{1}) [X.Finite] : Finite X.Subcomplex := by
  apply Finite.of_injective (fun A : X.Subcomplex => Set.ofPred (fun s : X.N => s.subcomplex ≤ A))
  intro A B h
  apply le_antisymm <;> rw [SSet.N.subcomplex_le_iff] <;> intro s hs
  · exact (Set.ext_iff.mp h s).mp hs
  · exact (Set.ext_iff.mp h s).mpr hs

abbrev region (A : X.Subcomplex) := Set.range (SSet.toTop.map A.ι)

lemma region_mono {A B : X.Subcomplex} (h : A ≤ B) : region A ⊆ region B := by
  rintro _ ⟨x, rfl⟩
  refine ⟨SSet.toTop.map (SSet.Subcomplex.homOfLE h) x, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.Subcomplex.homOfLE_ι]

lemma real_range (f : X ⟶ Y) : region (SSet.Subcomplex.range f) = Set.range (SSet.toTop.map f) := by
  let a := SSet.Subcomplex.toRange f
  have e : SSet.toTop.map a ≫ SSet.toTop.map (SSet.Subcomplex.range f).ι = SSet.toTop.map f := by
    rw [← Functor.map_comp, SSet.Subcomplex.toRange_ι]
  have h : Function.Surjective (SSet.toTop.map a) :=
    (epi_iff_surjective ((SSet.toTop ⋙ forget TopCat).map a)).mp (by infer_instance)
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := h x
    exact ⟨z, (ConcreteCategory.congr_hom e _).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨SSet.toTop.map a x, ConcreteCategory.congr_hom e _⟩

lemma region_pre (f : Y ⟶ X) (A : X.Subcomplex) :
    SSet.toTop.map f ⁻¹' region A = region (SSet.Subcomplex.range (pullback.snd A.ι f)) := by
  rw [real_range]
  simpa only [Set.image_univ, Set.preimage_univ] using preimage_real A.ι f Set.univ

lemma region_cover (p : SSet.toTop.obj X) :
    ∃ A : X.Subcomplex, A.toSSet.Finite ∧ p ∈ region A := by
  obtain ⟨n, f, x, rfl⟩ := covers p
  refine ⟨SSet.Subcomplex.range f, by infer_instance, ?_⟩
  rw [real_range]
  exact Set.mem_range_self x

lemma chartFinite (p : ℕ → SSet.toTop.obj X) (A : ℕ → X.Subcomplex) (ha : ∀ i, p i ∈ region (A i))
    (he : ∀ i j, i < j → p j ∉ region (A i)) [Y.Finite] (f : Y ⟶ X) :
    (Set.range p ∩ Set.range (SSet.toTop.map f)).Finite := by
  let J := {i : ℕ // p i ∈ Set.range (SSet.toTop.map f)}
  let g (i : J) := SSet.Subcomplex.range (pullback.snd (A i.val).ι f)
  have hs (i j : J) (h : i.val < j.val) : g i ≠ g j := by
    intro e
    have e' : SSet.toTop.map f ⁻¹' region (A i.val) = SSet.toTop.map f ⁻¹' region (A j.val) := by
      rw [region_pre, region_pre]
      exact congrArg region e
    obtain ⟨y, hy⟩ := j.property
    have l := Set.ext_iff.mp e' y
    rw [Set.mem_preimage, Set.mem_preimage, hy] at l
    exact he i j h (l.mpr (ha _))
  have := finite_sub Y
  have : Finite J := Finite.of_injective g (by
    intro i j e
    exact Subtype.ext (le_antisymm (not_lt.mp (fun h => hs _ _ h e.symm))
      (not_lt.mp (fun h => hs _ _ h e))))
  apply (Set.finite_range (fun i : J => p i.val)).subset
  rintro x ⟨⟨n, rfl⟩, h⟩
  exact ⟨⟨n, h⟩, rfl⟩

lemma finite_cover {K : Set (SSet.toTop.obj X)} (hK : IsCompact K) :
    ∃ A : X.Subcomplex, A.toSSet.Finite ∧ K ⊆ Set.range (SSet.toTop.map A.ι) := by
  classical
  by_contra h
  let I := SSet.toTop.obj X × X.Subcomplex
  let P (x : I) := x.1 ∈ K ∧ x.2.toSSet.Finite ∧ x.1 ∈ region x.2
  obtain ⟨u, hu, hsep⟩ := exists_seq_of_forall_finset_exists P
    (fun x y => y.1 ∉ region x.2) (by
      intro s hs
      let A (i : s) := i.val.2
      have hA : (⨆ i, A i).toSSet.Finite :=
        (SSet.finite_iSup_iff A).mpr (fun i => (hs _ i.property).2.1)
      have hn : ¬ K ⊆ region (⨆ i, A i) := fun hc => h ⟨_, hA, hc⟩
      obtain ⟨p, hp, hnp⟩ := Set.not_subset.mp hn
      obtain ⟨B, hB, hpB⟩ := region_cover p
      exact ⟨(p, B), ⟨hp, hB, hpB⟩, fun x hx hpx => hnp (region_mono (le_iSup A ⟨x, hx⟩) hpx)⟩)
  let p (n : ℕ) := (u n).1
  have closed (S : Set (SSet.toTop.obj X)) (hs : S ⊆ Set.range p) : IsClosed S := by
    apply chartClosed
    intro n f
    have t := realT1 X
    have hfin := chartFinite p (fun n => (u n).2) (fun i => (hu i).2.2) hsep f
    have hh := (hfin.subset (Set.inter_subset_inter_left (Set.range (SSet.toTop.map f)) hs))
    rw [show SSet.toTop.map f ⁻¹' S = SSet.toTop.map f ⁻¹' (S ∩ Set.range (SSet.toTop.map f)) by
      ext x; simp]
    exact hh.isClosed.preimage (SSet.toTop.map f).hom.continuous
  have hc := hK.of_isClosed_subset (closed _ (Set.Subset.refl _)) (by
    rintro _ ⟨i, rfl⟩; exact (hu i).1)
  have hd : _root_.IsDiscrete (Set.range p) := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    (fun S hs => ⟨S, closed S hs, Set.inter_eq_self_of_subset_left hs⟩)
  apply (Set.infinite_range_of_injective (f := p) ?_) (hc.finite hd)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (hsep _ _ l (show p j ∈ region (u i).2 from e ▸ (hu i).2.2)).elim
  · exact l
  · exact (hsep _ _ l (show p i ∈ region (u j).2 from e.symm ▸ (hu j).2.2)).elim

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

/- Every compact pair factors, as a square, through a weak equivalence. -/
def CompactApprox {U V : TopCat.{1}} (f : U ⟶ V) : Prop :=
  ∀ (K : Set U) (L : Set V), IsCompact K → IsCompact L →
    ∃ (A B : TopCat.{1}) (a : A ⟶ U) (b : B ⟶ V) (g : A ⟶ B),
      IsEmbedding a ∧ IsEmbedding b ∧ K ⊆ Set.range a ∧ L ⊆ Set.range b ∧
      a ≫ f = g ≫ b ∧ ∃ (C D : TopCat.{1}) (h : C ⟶ D) (p : A ⟶ C) (q : B ⟶ D)
      (r : C ⟶ U) (s : D ⟶ V), IsWeakHomotopyEquivalence h ∧
        p ≫ h = g ≫ q ∧ p ≫ r = a ∧ q ≫ s = b ∧ r ≫ f = h ≫ s

lemma pairStage {J : Type 1} [SmallCategory J] [IsFiltered J] {F G : J ⥤ SSet.{1}}
    (m : F ⟶ G) {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d)
    (f : c.pt ⟶ d.pt) (hf : ∀ j, c.ι.app j ≫ f = m.app j ≫ d.ι.app j)
    {A B : SSet.{1}} [A.Finite] [B.Finite] (a : A ⟶ c.pt) (b : B ⟶ d.pt)
    (g : A ⟶ B) (e : a ≫ f = g ≫ b) :
    ∃ (i : J) (p : A ⟶ F.obj i) (q : B ⟶ G.obj i),
      p ≫ m.app i = g ≫ q ∧ p ≫ c.ι.app i = a ∧ q ≫ d.ι.app i = b := by
  obtain ⟨i, p, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
  obtain ⟨j, q, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hd b
  rw [Category.assoc, hf, ← Category.assoc, ← Category.assoc g] at e
  obtain ⟨k, u, v, h⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hd _ _ e
  refine ⟨k, p ≫ F.map u, q ≫ G.map v, ?_, ?_, ?_⟩
  · rw [Category.assoc, m.naturality, ← Category.assoc, h, Category.assoc]
  · rw [Category.assoc, c.w]
  · rw [Category.assoc, d.w]

lemma compactApprox {J : Type 1} [SmallCategory J] [IsFiltered J] {F G : J ⥤ SSet.{1}}
    (m : F ⟶ G) {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d)
    (f : c.pt ⟶ d.pt) (hf : ∀ j, c.ι.app j ≫ f = m.app j ≫ d.ι.app j)
    (hw : ∀ i, WeakEquivalence (m.app i)) : CompactApprox (SSet.toTop.map f) := by
  intro K L hK hL
  obtain ⟨A, hA, eA⟩ := finite_cover hK
  obtain ⟨B, hB, eB⟩ := finite_cover hL
  let R := SSet.Subcomplex.range (A.ι ≫ f)
  let T : d.pt.Subcomplex := B ⊔ R
  have ht : T.toSSet.Finite := by
    let U : Bool → d.pt.Subcomplex := fun i => if i then R else B
    have e : T = ⨆ i, U i := by simp [T, U, iSup_bool_eq, sup_comm]
    rw [e, SSet.finite_iSup_iff]
    intro i; cases i
    · exact hB
    · exact SSet.finite_range _
  let g := SSet.Subcomplex.toRange (A.ι ≫ f) ≫
    SSet.Subcomplex.homOfLE (show R ≤ T from le_sup_right)
  have e : A.ι ≫ f = g ≫ T.ι := by
    unfold g
    rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
    exact (SSet.Subcomplex.toRange_ι _).symm
  obtain ⟨i, p, q, h₁, h₂, h₃⟩ := pairStage m hc hd f hf A.ι T.ι g e
  refine ⟨_, _, SSet.toTop.map A.ι, SSet.toTop.map T.ι, SSet.toTop.map g,
    (embedding A.ι).toIsEmbedding, (embedding T.ι).toIsEmbedding, eA,
    eB.trans (region_mono le_sup_left), ?_, _, _, SSet.toTop.map (m.app i),
    SSet.toTop.map p, SSet.toTop.map q, SSet.toTop.map (c.ι.app i),
    SSet.toTop.map (d.ι.app i), hw i, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← Functor.map_comp, e, h₁, h₂, h₃, hf]

section CompactPairs
open scoped unitInterval
variable {U V A B : TopCat.{1}} {D : Type} [TopologicalSpace D]

lemma liftCont {a : A ⟶ U} (ha : IsEmbedding a) (u : C(D, U))
    (hu : Set.range u ⊆ Set.range a) : ∃ w : C(D, A), a.hom.comp w = u := by
  choose w hw using (fun d => hu (Set.mem_range_self d))
  have e : (a : A → U) ∘ w = u := funext hw
  exact ⟨⟨w, ha.continuous_iff.mpr (by rw [e]; exact u.continuous)⟩, ContinuousMap.ext hw⟩

lemma liftRel {b : B ⟶ V} (hb : IsEmbedding b) {u v : C(D, V)} {S : Set D}
    (H : u.HomotopyRel v S) (h : Set.range H ⊆ Set.range b)
    {x y : C(D, B)} (hx : b.hom.comp x = u) (hy : b.hom.comp y = v) :
    x.HomotopicRel y S := by
  subst u v
  obtain ⟨w, hw⟩ := liftCont hb H.toHomotopy.toContinuousMap h
  have e (t : I) (z : D) : b (w (t, z)) = H (t, z) := DFunLike.congr_fun hw (t, z)
  refine ⟨⟨⟨w, ?_, ?_⟩, ?_⟩⟩
  · intro z; exact hb.injective ((e 0 z).trans (H.apply_zero z))
  · intro z; exact hb.injective ((e 1 z).trans (H.apply_one z))
  · intro t z hz; exact hb.injective ((e t z).trans (H.eq_fst t hz))

lemma eqLoop (n : ℕ) (x : U) (u v : GenLoop (Fin n) U x) :
    loopClass n x u = loopClass n x v ↔ u.val.HomotopicRel v.val (Cube.boundary _) :=
  Quotient.eq

lemma approxSurj {f : U ⟶ V} (hc : CompactApprox f) (n : ℕ) (hn : 0 < n) (x : U)
    (z : GenLoop (Fin n) V (f x)) : ∃ w : GenLoop (Fin n) U x,
      loopClass n (f x) (mapLoop f n x w) = loopClass n (f x) z := by
  obtain ⟨A, B, a, b, g, _, hb, ka, kb, ab, C, D, h, p, q, r, s, hh, ph, pr, qs, rf⟩ :=
    hc {x} (Set.range z.val) isCompact_singleton (isCompact_range z.val.continuous)
  obtain ⟨x', hx⟩ := ka (Set.mem_singleton x)
  have he : b (g x') = f x := (ConcreteCategory.congr_hom ab x').symm.trans (congrArg f hx)
  obtain ⟨l, hl⟩ := liftCont hb z.val kb
  let z' : GenLoop (Fin n) D (h (p x')) := ⟨q.hom.comp l, by
    intro t ht
    have ht' : l t = g x' := hb.injective ((DFunLike.congr_fun hl t).trans
      ((z.property t ht).trans he.symm))
    exact (congrArg q ht').trans (ConcreteCategory.congr_hom ph x').symm⟩
  obtain ⟨w, hw⟩ := (hh.2.2 n hn (p x')).1 z'
  have er : r (p x') = x := (ConcreteCategory.congr_hom pr x').trans hx
  let w' : GenLoop (Fin n) U x := ⟨r.hom.comp w.val, fun t ht =>
    (congrArg r (w.property t ht)).trans er⟩
  refine ⟨w', (eqLoop ..).mpr ?_⟩
  have ht := ((eqLoop ..).mp hw).comp_continuousMap s.hom
  have eq₁ : s.hom.comp (mapLoop h n (p x') w).val = (mapLoop f n x w').val := by
    ext t; exact (ConcreteCategory.congr_hom rf (w.val t)).symm
  have eq₂ : s.hom.comp z'.val = z.val := by
    ext t; exact (ConcreteCategory.congr_hom qs (l t)).trans (DFunLike.congr_fun hl t)
  rwa [eq₁, eq₂] at ht

lemma approxInj {f : U ⟶ V} (hc : CompactApprox f) (n : ℕ) (hn : 0 < n) (x : U)
    (z w : GenLoop (Fin n) U x)
    (hw : loopClass n (f x) (mapLoop f n x z) = loopClass n (f x) (mapLoop f n x w)) :
    loopClass n x z = loopClass n x w := by
  obtain ⟨H⟩ := (eqLoop ..).mp hw
  obtain ⟨A, B, a, b, g, ha, hb, ka, kb, ab, C, D, h, p, q, r, s, hh, ph, pr, _, _⟩ :=
    hc ({x} ∪ Set.range z.val ∪ Set.range w.val) (Set.range H)
      ((isCompact_singleton.union (isCompact_range z.val.continuous)).union
        (isCompact_range w.val.continuous)) (isCompact_range H.continuous)
  obtain ⟨x', hx⟩ := ka (Or.inl (Or.inl (Set.mem_singleton x)))
  obtain ⟨u, hu⟩ := liftCont ha z.val (fun _ hy => ka (Or.inl (Or.inr hy)))
  obtain ⟨v, hv⟩ := liftCont ha w.val (fun _ hy => ka (Or.inr hy))
  let z' : GenLoop (Fin n) C (p x') := ⟨p.hom.comp u, fun t ht => congrArg p (ha.injective
    ((DFunLike.congr_fun hu t).trans ((z.property t ht).trans hx.symm)))⟩
  let w' : GenLoop (Fin n) C (p x') := ⟨p.hom.comp v, fun t ht => congrArg p (ha.injective
    ((DFunLike.congr_fun hv t).trans ((w.property t ht).trans hx.symm)))⟩
  have eq₁ : b.hom.comp (g.hom.comp u) = (mapLoop f n x z).val := by
    ext t
    exact (ConcreteCategory.congr_hom ab (u t)).symm.trans (congrArg f (DFunLike.congr_fun hu t))
  have eq₂ : b.hom.comp (g.hom.comp v) = (mapLoop f n x w).val := by
    ext t
    exact (ConcreteCategory.congr_hom ab (v t)).symm.trans (congrArg f (DFunLike.congr_fun hv t))
  have l := (liftRel hb H kb eq₁ eq₂).comp_continuousMap q.hom
  have e₁ : q.hom.comp (g.hom.comp u) = (mapLoop h n (p x') z').val := by
    ext t; exact (ConcreteCategory.congr_hom ph (u t)).symm
  have e₂ : q.hom.comp (g.hom.comp v) = (mapLoop h n (p x') w').val := by
    ext t; exact (ConcreteCategory.congr_hom ph (v t)).symm
  rw [e₁, e₂] at l
  have j := (hh.2.2 n hn (p x')).2 z' w' ((eqLoop ..).mpr l)
  have k := ((eqLoop ..).mp j).comp_continuousMap r.hom
  have f₁ : r.hom.comp z'.val = z.val := by
    ext t; exact (ConcreteCategory.congr_hom pr (u t)).trans (DFunLike.congr_fun hu t)
  have f₂ : r.hom.comp w'.val = w.val := by
    ext t; exact (ConcreteCategory.congr_hom pr (v t)).trans (DFunLike.congr_fun hv t)
  rw [f₁, f₂] at k
  exact (eqLoop ..).mpr k

theorem approxWeak {f : U ⟶ V} (hc : CompactApprox f) : IsWeakHomotopyEquivalence f := by
  refine ⟨?_, ?_, fun n hn x => ⟨approxSurj hc n hn x, approxInj hc n hn x⟩⟩
  · intro y
    obtain ⟨A, B, a, b, g, _, _, _, kb, _, C, D, h, p, q, r, s, hh, _, _, qs, rf⟩ :=
      hc ∅ {y} isCompact_empty isCompact_singleton
    obtain ⟨z, hz⟩ := kb (Set.mem_singleton y)
    obtain ⟨w, hw⟩ := hh.1 (q z)
    have h₁ : f (r w) = s (h w) := ConcreteCategory.congr_hom rf w
    have h₂ : s (q z) = y := (ConcreteCategory.congr_hom qs z).trans hz
    exact ⟨r w, h₁.symm ▸ h₂ ▸ hw.map s.hom.continuous⟩
  · rintro x y ⟨H⟩
    obtain ⟨A, B, a, b, g, _, hb, ka, kb, ab, C, D, h, p, q, r, s, hh, ph, pr, _, _⟩ :=
      hc {x, y} (Set.range H) (Set.finite_singleton y |>.insert x).isCompact
        (isCompact_range H.continuous)
    obtain ⟨x', hx⟩ := ka (Set.mem_insert x _)
    obtain ⟨y', hy⟩ := ka (Set.mem_insert_of_mem x (Set.mem_singleton y))
    obtain ⟨l, hl⟩ := liftCont hb H.toContinuousMap kb
    have e₁ : b (g x') = f x := (ConcreteCategory.congr_hom ab x').symm.trans (congrArg f hx)
    have e₂ : b (g y') = f y := (ConcreteCategory.congr_hom ab y').symm.trans (congrArg f hy)
    have hL : Joined (g x') (g y') := ⟨⟨l,
      hb.injective ((DFunLike.congr_fun hl 0).trans (H.source.trans e₁.symm)),
      hb.injective ((DFunLike.congr_fun hl 1).trans (H.target.trans e₂.symm))⟩⟩
    have hh' := hL.map q.hom.continuous
    have e₃ : h (p x') = q (g x') := ConcreteCategory.congr_hom ph x'
    have e₄ : h (p y') = q (g y') := ConcreteCategory.congr_hom ph y'
    have j : Joined (h (p x')) (h (p y')) := by rw [e₃, e₄]; exact hh'
    have e₅ : r (p x') = x := (ConcreteCategory.congr_hom pr x').trans hx
    have e₆ : r (p y') = y := (ConcreteCategory.congr_hom pr y').trans hy
    rw [← e₅, ← e₆]
    exact (hh.2.1 _ _ j).map r.hom.continuous

end CompactPairs

theorem realization_filtered {J : Type 1} [Category.{0} J] [IsFiltered J]
    [HasColimitsOfShape J SSet.{1}] {F G : J ⥤ SSet.{1}} (f : F ⟶ G)
    (h : ∀ j, WeakEquivalence (f.app j)) : WeakEquivalence (colim.map f) := by
  have : FinallySmall.{1} J := finallySmall_of_essentiallySmall _
  let u := FinallySmall.fromFilteredFinalModel.{1} J
  have hc := (Functor.Final.isColimitWhiskerEquiv u (colimit.cocone F)).symm (colimit.isColimit F)
  have hd := (Functor.Final.isColimitWhiskerEquiv u (colimit.cocone G)).symm (colimit.isColimit G)
  exact approxWeak (compactApprox (Functor.whiskerLeft u f) hc hd (colim.map f)
    (fun j => colimit.ι_map f (u.obj j)) (fun j => h (u.obj j)))

end RealPoint

end

noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes PointedMotivicModels PointedMotivicQuotients MotivicCanonicalPowerModels

variable {k : Type} [Field k] {P : SmoothProductSystem k} {A : StandardSchemes P}

namespace SmashProof

open MonoidalCategory CartesianMonoidalCategory SimplicialDerivedModels
local instance spClosed : MonoidalClosed (Spaces (k := k)) :=
  MonoidalClosed.FunctorCategory.monoidalClosed

variable {X Y : PointedSpaces (k := k)}

open MonoidalClosed (curry uncurry pre curry_pre_app curry_natural_left uncurry_injective
  uncurry_pre_app uncurry_natural_left uncurry_natural_right uncurry_curry curry_natural_right
  curry_injective curry')

lemma eRight {U V : SSet.{1}} (f : U ⟶ V) (T : SSet.{1}) :
    eHomWhiskerRight SSet f T = (pre f).app T :=
  SSet.precomposition_eq f T

lemma eLeft (U : SSet.{1}) {V T : SSet.{1}} (f : V ⟶ T) :
    eHomWhiskerLeft SSet U f = (ihom U).map f := by
  ext n p
  rfl

lemma eCurry {U V : SSet.{1}} (f : U ⟶ V) : eHomEquiv SSet f = curry' f := by
  ext n p
  rfl

variable {V L : Spaces (k := k)} {W Z : PointedSpaces (k := k)}

abbrev base (Z : PointedSpaces (k := k)) (V : Spaces (k := k)) : V ⟶ Z.right :=
  isTerminalTensorUnit.from V ≫ Z.hom

@[reassoc (attr := simp)] lemma comp_base (f : L ⟶ V) (Z : PointedSpaces (k := k)) :
    f ≫ base Z V = base Z L := by
  unfold base
  rw [← Category.assoc, isTerminalTensorUnit.hom_ext (f ≫ _) (isTerminalTensorUnit.from L)]

def rawExp (W Z : PointedSpaces (k := k)) : Spaces (k := k) :=
  pullback ((pre W.hom).app Z.right) (curry (base Z ((𝟙_ _) ⊗ (𝟙_ _))))

def place (a : W.right ⊗ V ⟶ Z.right) (ha : W.hom ▷ V ≫ a = base Z _) : V ⟶ rawExp W Z :=
  pullback.lift (curry a) (isTerminalTensorUnit.from V) (by
    rw [curry_pre_app, ha, ← curry_natural_left, comp_base])

def pointedExp (W Z : PointedSpaces (k := k)) : PointedSpaces (k := k) :=
  Under.mk (place (W := W) (Z := Z) (base Z _) (comp_base _ _))

def out (a : V ⟶ (pointedExp W Z).right) : W.right ⊗ V ⟶ Z.right :=
  uncurry (a ≫ pullback.fst ((pre W.hom).app Z.right) (curry (base Z ((𝟙_ _) ⊗ (𝟙_ _)))))

lemma out_inj : Function.Injective (out (V := V) (W := W) (Z := Z)) := by
  intro a b hab
  apply pullback.hom_ext
  · exact uncurry_injective hab
  · exact isTerminalTensorUnit.hom_ext _ _

lemma out_based (a : V ⟶ (pointedExp W Z).right) : W.hom ▷ V ≫ out a = base Z _ := by
  unfold out
  rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc,
    uncurry_natural_left, uncurry_curry, comp_base]

@[simp] lemma out_place (a : W.right ⊗ V ⟶ Z.right) (ha : W.hom ▷ V ≫ a = base Z _) :
    out (W := W) (Z := Z) (place (W := W) (Z := Z) a ha) = a := by
  unfold out place
  rw [pullback.lift_fst, uncurry_curry]

lemma out_comp (f : L ⟶ V) (a : V ⟶ (pointedExp W Z).right) :
    out (f ≫ a) = W.right ◁ f ≫ out a := by
  unfold out
  rw [Category.assoc, uncurry_natural_left]

@[simp] lemma out_base : out (base (pointedExp W Z) V) = base Z _ := by
  rw [show base (pointedExp W Z) V = isTerminalTensorUnit.from V ≫ (pointedExp W Z).hom from rfl,
    out_comp, show out (pointedExp W Z).hom = base Z _ from out_place _ (comp_base _ _), comp_base]

open Enriched.FunctorCategory
variable {K Ls : SSet.{1}}
abbrev constS (k : Type) [Field k] (K : SSet.{1}) : Spaces (k := k) :=
  (Functor.const _).obj K

def decode (p : K ⟶ enrichedHom SSet.{1} V L) : V ⊗ constS k K ⟶ L where
  app j := uncurry (p ≫ enrichedHomπ SSet V L j)
  naturality i j f := by
    change (V.map f ⊗ₘ 𝟙 K) ≫ uncurry _ = uncurry _ ≫ L.map f
    rw [tensorHom_id, ← uncurry_pre_app, ← uncurry_natural_right, Category.assoc,
      Category.assoc, ← eRight,
      ← eLeft, enrichedHom_condition]

def encode (p : V ⊗ constS k K ⟶ L) : K ⟶ enrichedHom SSet.{1} V L :=
  end_.lift (fun j => curry (p.app j)) (by
    intro i j f
    change curry (p.app i) ≫ eHomWhiskerLeft SSet.{1} (V.obj i) (L.map f) =
      curry (p.app j) ≫ eHomWhiskerRight SSet.{1} (V.map f) (L.obj j)
    rw [eRight,
      eLeft, curry_pre_app, ← curry_natural_right]
    congr 1
    have h := p.naturality f
    change (V.map f ⊗ₘ 𝟙 K) ≫ p.app j = p.app i ≫ L.map f at h
    rw [tensorHom_id] at h
    exact h.symm)

@[simp] lemma decode_encode (p : V ⊗ constS k K ⟶ L) : decode (encode p) = p := by
  apply NatTrans.ext; funext j
  simp [decode, encode, enrichedHomπ]

lemma decode_inj : Function.Injective (decode (K := K) (V := V) (L := L)) := by
  intro a b h
  apply end_.hom_ext
  intro j
  exact uncurry_injective (NatTrans.congr_app h j)

lemma decode_left (f : Ls ⟶ K) (p : K ⟶ enrichedHom SSet.{1} V L) :
    decode (f ≫ p) = V ◁ (Functor.const _).map f ≫ decode p := by
  apply NatTrans.ext; funext j
  change uncurry ((f ≫ p) ≫ _) = _ ◁ f ≫ uncurry _
  rw [Category.assoc, uncurry_natural_left]

lemma pre_pi {U : Spaces (k := k)} (f : U ⟶ V) (j : (SmoothScheme k)ᵒᵖ) :
    eHomWhiskerRight SSet.{1} f L ≫ enrichedHomπ SSet U L j =
      enrichedHomπ SSet V L j ≫ (pre (f.app j)).app (L.obj j) := by
  rw [← eRight]
  change (λ_ _).inv ≫ _ ▷ _ ≫ enrichedComp SSet U V L ≫ end_.π _ j = _
  rw [enrichedComp_π, tensorHom_def_assoc, ← comp_whiskerRight_assoc]
  change (λ_ _).inv ≫
    (Enriched.FunctorCategory.homEquiv SSet f ≫ enrichedHomπ SSet U V j) ▷ _ ≫ _ = _
  rw [homEquiv_apply_π]
  ext n x
  rfl

lemma decode_pre {U : Spaces (k := k)} (f : U ⟶ V) (p : K ⟶ enrichedHom SSet.{1} V L) :
    decode (p ≫ eHomWhiskerRight SSet.{1} f L) = f ▷ constS k K ≫ decode p := by
  apply NatTrans.ext; funext j
  change uncurry ((p ≫ _) ≫ enrichedHomπ SSet U L j) = f.app j ▷ K ≫ uncurry _
  rw [Category.assoc, pre_pi, ← Category.assoc, uncurry_pre_app]

lemma decode_base (f : K ⟶ 𝟙_ SSet.{1}) (Z : PointedSpaces (k := k)) :
    decode (f ≫ eHomEquiv SSet Z.hom) = base Z _ := by
  rw [decode_left]
  have he : decode (eHomEquiv SSet Z.hom) = base Z _ := by
    apply NatTrans.ext; funext j
    change uncurry (Enriched.FunctorCategory.homEquiv SSet.{1} Z.hom ≫
      enrichedHomπ SSet.{1} (𝟙_ (Spaces (k := k))) Z.right j) =
      (isTerminalTensorUnit.from ((𝟙_ (Spaces (k := k))) ⊗ constS k (𝟙_ SSet.{1}))).app j ≫
        Z.hom.app j
    rw [homEquiv_apply_π, eCurry, curry', uncurry_curry]
    rfl
  rw [he, comp_base]

def probe (p : K ⟶ basedMapping X Z) : X.right ⊗ constS k K ⟶ Z.right :=
  decode (p ≫ pullback.fst (eHomWhiskerRight SSet.{1} X.hom Z.right) (eHomEquiv SSet.{1} Z.hom))

lemma probe_inj : Function.Injective (probe (X := X) (Z := Z) (K := K)) := by
  intro a b h
  apply pullback.hom_ext
  · exact decode_inj h
  · exact isTerminalTensorUnit.hom_ext _ _

lemma probe_based (p : K ⟶ basedMapping X Z) : X.hom ▷ constS k K ≫ probe p = base Z _ := by
  unfold probe
  rw [← decode_pre, Category.assoc, pullback.condition, ← Category.assoc, decode_base]

def packProbe (p : X.right ⊗ constS k K ⟶ Z.right) (hp : X.hom ▷ constS k K ≫ p = base Z _) :
    K ⟶ basedMapping X Z :=
  pullback.lift (encode p) (isTerminalTensorUnit.from K) (by
    apply decode_inj
    rw [decode_pre, decode_encode, hp, decode_base])

@[simp] lemma probe_packProbe (p : X.right ⊗ constS k K ⟶ Z.right)
    (hp : X.hom ▷ constS k K ≫ p = base Z _) :
    probe (packProbe (X := X) (Z := Z) p hp) = p := by
  unfold packProbe probe
  rw [pullback.lift_fst, decode_encode]

lemma probe_left (f : Ls ⟶ K) (p : K ⟶ basedMapping X Z) :
    probe (f ≫ p) = X.right ◁ (Functor.const _).map f ≫ probe p := by
  unfold probe
  rw [Category.assoc, decode_left]

lemma probe_pre (f : X ⟶ Y) (p : K ⟶ basedMapping Y Z) :
    probe (p ≫ basedPrecomposition f Z) = f.right ▷ constS k K ≫ probe p := by
  unfold basedPrecomposition probe
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, decode_pre]

def swapProd (W X : PointedSpaces (k := k)) : W.right ⊗ X.right ≅ prod X.right W.right where
  hom := prod.lift (snd _ _) (fst _ _)
  inv := lift prod.snd prod.fst
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

def q (W X : PointedSpaces (k := k)) : W.right ⊗ X.right ⟶ (smash X W).right :=
  (swapProd W X).hom ≫ smashQuotient X W

lemma q_left (W X : PointedSpaces (k := k)) :
    W.hom ▷ X.right ≫ q W X = base (smash X W) _ := by
  have e : W.hom ▷ X.right ≫ (swapProd W X).hom =
      snd _ _ ≫ pushout.inl X.hom W.hom ≫ wedgeToProduct X W := by
    apply prod.hom_ext <;> simp [swapProd, wedgeToProduct]
    rfl
  unfold q smashQuotient base
  rw [← Category.assoc, e, Category.assoc, Category.assoc, pushout.condition,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (smash X W).hom) (isTerminalTensorUnit.hom_ext _ _)

lemma q_right (W X : PointedSpaces (k := k)) :
    W.right ◁ X.hom ≫ q W X = base (smash X W) _ := by
  have e : W.right ◁ X.hom ≫ (swapProd W X).hom =
      fst _ _ ≫ pushout.inr X.hom W.hom ≫ wedgeToProduct X W := by
    apply prod.hom_ext <;> simp [swapProd, wedgeToProduct]
    rfl
  unfold q smashQuotient base
  rw [← Category.assoc, e, Category.assoc, Category.assoc, pushout.condition,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (smash X W).hom) (isTerminalTensorUnit.hom_ext _ _)

lemma q_nat (W : PointedSpaces (k := k)) (f : X ⟶ Y) :
    q W X ≫ (smashMap f (𝟙 W)).right = W.right ◁ f.right ≫ q W Y := by
  simp only [q, smashQuotient, smashMap, Under.homMk_right, pushout.map,
    Category.assoc, pushout.inl_desc]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply prod.hom_ext <;> simp [swapProd]

lemma smash_square (W X : PointedSpaces (k := k)) (V : Spaces (k := k)) :
    IsPushout (wedgeToProduct X W ▷ V) (isTerminalTensorUnit.from (wedge X W) ▷ V)
      (smashQuotient X W ▷ V) ((smash X W).hom ▷ V) :=
  (IsPushout.of_hasPushout (wedgeToProduct X W) (isTerminalTensorUnit.from (wedge X W))).map
    (tensorRight V)

lemma smash_ext {a b : (smash X W).right ⊗ V ⟶ Z.right}
    (ha : (smash X W).hom ▷ V ≫ a = base Z _) (hb : (smash X W).hom ▷ V ≫ b = base Z _)
    (h : q W X ▷ V ≫ a = q W X ▷ V ≫ b) : a = b := by
  apply (smash_square W X V).hom_ext _ (ha.trans hb.symm)
  rw [q, comp_whiskerRight, Category.assoc, Category.assoc] at h
  exact (cancel_epi ((swapProd W X).hom ▷ V)).mp h

lemma smash_lift (a : (W.right ⊗ X.right) ⊗ V ⟶ Z.right)
    (hw : (W.hom ▷ X.right) ▷ V ≫ a = base Z _)
    (hx : (W.right ◁ X.hom) ▷ V ≫ a = base Z _) :
    ∃ b : (smash X W).right ⊗ V ⟶ Z.right,
      (smash X W).hom ▷ V ≫ b = base Z _ ∧ q W X ▷ V ≫ b = a := by
  let c := (swapProd W X).inv ▷ V ≫ a
  have h : wedgeToProduct X W ▷ V ≫ c =
      isTerminalTensorUnit.from (wedge X W) ▷ V ≫ base Z _ := by
    apply ((IsPushout.of_hasPushout X.hom W.hom).map (tensorRight V)).hom_ext
    · have e : pushout.inl X.hom W.hom ≫ wedgeToProduct X W ≫ (swapProd W X).inv =
          (λ_ X.right).inv ≫ W.hom ▷ X.right := by
        ext <;> simp [swapProd, wedgeToProduct]
        rfl
      change pushout.inl X.hom W.hom ▷ V ≫ _ = pushout.inl X.hom W.hom ▷ V ≫ _
      unfold c
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, e,
        comp_whiskerRight_assoc, hw, comp_base, comp_base]
      exact (comp_base _ _).symm
    · have e : pushout.inr X.hom W.hom ≫ wedgeToProduct X W ≫ (swapProd W X).inv =
          (ρ_ W.right).inv ≫ W.right ◁ X.hom := by
        ext <;> simp [swapProd, wedgeToProduct]
        rfl
      change pushout.inr X.hom W.hom ▷ V ≫ _ = pushout.inr X.hom W.hom ▷ V ≫ _
      unfold c
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, e,
        comp_whiskerRight_assoc, hx, comp_base, comp_base]
      exact (comp_base _ _).symm
  refine ⟨(smash_square W X V).desc c (base Z _) h, (smash_square W X V).inr_desc _ _ _, ?_⟩
  rw [q, comp_whiskerRight_assoc, (smash_square W X V).inl_desc]
  unfold c
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

def paired (p : K ⟶ basedMapping (smash X W) Z) :
    W.right ⊗ (X.right ⊗ constS k K) ⟶ Z.right :=
  (α_ _ _ _).inv ≫ q W X ▷ constS k K ≫ probe p

lemma paired_left (p : K ⟶ basedMapping (smash X W) Z) :
    W.hom ▷ (X.right ⊗ constS k K) ≫ paired p = base Z _ := by
  unfold paired
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, q_left]
  unfold base
  rw [comp_whiskerRight_assoc, probe_based]
  rw [comp_base, comp_base]

lemma paired_right (p : K ⟶ basedMapping (smash X W) Z) :
    W.right ◁ (X.hom ▷ constS k K) ≫ paired p = base Z _ := by
  unfold paired
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, q_right]
  unfold base
  rw [comp_whiskerRight_assoc, probe_based]
  rw [comp_base, comp_base]

def transposeProbe (p : K ⟶ basedMapping (smash X W) Z) : K ⟶ basedMapping X (pointedExp W Z) :=
  packProbe (X := X) (Z := pointedExp W Z) (place (paired p) (paired_left p)) (by
    apply out_inj
    rw [out_comp, out_place, paired_right, out_base])

lemma transposeProbe_spec (p : K ⟶ basedMapping (smash X W) Z) :
    out (probe (transposeProbe p)) = paired p := by
  unfold transposeProbe
  rw [probe_packProbe, out_place]

def adjHom (X W Z : PointedSpaces (k := k)) :
    basedMapping (smash X W) Z ⟶ basedMapping X (pointedExp W Z) :=
  transposeProbe (𝟙 _)

lemma adjHom_spec (p : K ⟶ basedMapping (smash X W) Z) :
    out (probe (p ≫ adjHom X W Z)) = paired p := by
  rw [probe_left, out_comp, adjHom, transposeProbe_spec]
  unfold paired
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← probe_left, Category.comp_id]

lemma adjHom_injective (a b : K ⟶ basedMapping (smash X W) Z)
    (h : a ≫ adjHom X W Z = b ≫ adjHom X W Z) : a = b := by
  have he : paired a = paired b := by rw [← adjHom_spec, ← adjHom_spec b, h]
  exact probe_inj (smash_ext (probe_based a) (probe_based b)
    ((cancel_epi (α_ _ _ _).inv).mp he))

lemma adjHom_surjective (p : K ⟶ basedMapping X (pointedExp W Z)) :
    ∃ a : K ⟶ basedMapping (smash X W) Z, a ≫ adjHom X W Z = p := by
  let b := (α_ W.right X.right (constS k K)).hom ≫ out (probe p)
  have hw : W.hom ▷ X.right ▷ constS k K ≫ b = base Z _ := by
    unfold b
    rw [associator_naturality_left_assoc, out_based, comp_base]
  have hx : (W.right ◁ X.hom) ▷ constS k K ≫ b = base Z _ := by
    unfold b
    rw [associator_naturality_middle_assoc, ← out_comp, probe_based, out_base, comp_base]
  obtain ⟨a, ha, he⟩ := smash_lift b hw hx
  refine ⟨packProbe a ha, probe_inj (out_inj ?_)⟩
  rw [adjHom_spec, paired, probe_packProbe, he]
  exact Iso.inv_hom_id_assoc _ _

def adjIso (X W Z : PointedSpaces (k := k)) :
    basedMapping (smash X W) Z ≅ basedMapping X (pointedExp W Z) where
  hom := adjHom X W Z
  inv := (adjHom_surjective (X := X) (W := W) (Z := Z) (𝟙 _)).choose
  inv_hom_id := (adjHom_surjective (𝟙 _)).choose_spec
  hom_inv_id := by
    apply adjHom_injective
    rw [Category.assoc, (adjHom_surjective (𝟙 _)).choose_spec, Category.comp_id, Category.id_comp]

theorem adjNat (f : X ⟶ Y) (W Z : PointedSpaces (k := k)) :
    basedPrecomposition (smashMap f (𝟙 W)) Z ≫ (adjIso X W Z).hom =
      (adjIso Y W Z).hom ≫ basedPrecomposition f (pointedExp W Z) := by
  apply probe_inj
  apply out_inj
  change out (probe (_ ≫ adjHom X W Z)) = out (probe (adjHom Y W Z ≫ _))
  rw [adjHom_spec, probe_pre, out_comp, adjHom, transposeProbe_spec]
  unfold paired
  rw [← Category.id_comp (basedPrecomposition _ _), probe_pre,
    ← comp_whiskerRight_assoc, q_nat, comp_whiskerRight_assoc,
    associator_inv_naturality_middle_assoc]

/- The pushout-product statement for the weak equivalence defined using `SSet.toTop`. -/
def SimplicialCorner : Prop :=
  ∀ {U V L R B : SSet.{1}} (j : U ⟶ V) (i : L ⟶ R) [Mono i],
    WeakEquivalence i → ∀ (l : V ⊗ L ⟶ B) (r : U ⊗ R ⟶ B),
    IsPushout (j ▷ L) (U ◁ i) l r → ∀ (a : B ⟶ V ⊗ R),
    l ≫ a = V ◁ i → WeakEquivalence a

local instance ssetAB : AB5OfSize.{1, 1} SSet.{1} where
  ofShape _ _ _ := inferInstanceAs (HasExactColimitsOfShape _ (SimplexCategoryᵒᵖ ⥤ Type 1))

section Corner
variable {U V L R : Spaces (k := k)} (j : U ⟶ V) (i : L ⟶ R)

abbrev corner : pushout (j ▷ L) (U ◁ i) ⟶ V ⊗ R :=
  ((MonoidalCategory.Arrow.pushoutProduct.obj (Arrow.mk j)).obj (Arrow.mk i)).hom

@[reassoc] lemma inl_corner : pushout.inl (j ▷ L) (U ◁ i) ≫ corner j i = V ◁ i :=
  pushout.inl_desc _ _ _

@[reassoc] lemma inr_corner : pushout.inr (j ▷ L) (U ◁ i) ≫ corner j i = j ▷ R :=
  pushout.inr_desc _ _ _

lemma corner_mono [Mono j] [Mono i] : Mono (corner j i) := by
  let a := Arrow.mk j
  let b := Arrow.mk i
  have : Mono a.hom := ‹Mono j›
  have : Mono b.hom := ‹Mono i›
  exact inferInstanceAs (Mono (((MonoidalCategory.Arrow.pushoutProduct.obj a).obj b).hom))

lemma corner_weak (sc : SimplicialCorner) [Mono i] (hi : NisWeakEquivalence i) :
    NisWeakEquivalence (corner j i) := by
  intro x
  let G := x.presheafFiber (A := SSet.{1})
  let h := (IsPushout.of_hasPushout (j ▷ L) (U ◁ i)).map G
  let e := CartesianMonoidalCategory.prodComparisonIso G
  let l := (e V L).inv ≫ G.map (pushout.inl (j ▷ L) (U ◁ i))
  let r := (e U R).inv ≫ G.map (pushout.inr (j ▷ L) (U ◁ i))
  have hp : IsPushout (G.map j ▷ G.obj L) (G.obj U ◁ G.map i) l r := by
    refine h.of_iso (e U L) (e V L) (e U R) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact prodComparison_natural_whiskerRight _ _
    · exact prodComparison_natural_whiskerLeft _ _
    · simp only [l, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · simp only [r, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  have hm : WeakEquivalence (G.map (corner j i) ≫ (e V R).hom) := by
    refine sc (G.map j) (G.map i) (hi x) l r hp _ ?_
    unfold l
    rw [Category.assoc, ← G.map_comp_assoc, inl_corner, Iso.inv_comp_eq]
    exact prodComparison_natural_whiskerLeft _ _
  exact SSet.weakEquivalence_of_iso_square _ _ (Iso.refl _) (e V R) (Category.id_comp _).symm hm

lemma extendCorner (sc : SimplicialCorner) [Mono j] [Mono i] (hi : NisWeakEquivalence i)
    {T : Spaces (k := k)} (hT : IsNisFibrant T) (a : V ⊗ L ⟶ T) (b : U ⊗ R ⟶ T)
    (hab : j ▷ L ≫ a = U ◁ i ≫ b) :
    ∃ c : V ⊗ R ⟶ T, V ◁ i ≫ c = a ∧ j ▷ R ≫ c = b := by
  have := corner_mono j i
  have := hT _ _ (corner j i) (fun _ => by infer_instance) (corner_weak j i sc hi)
  have s : CommSq (pushout.desc a b hab) (corner j i) (terminal.from T) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨s.lift, ?_, ?_⟩
  · simpa only [inl_corner_assoc, pushout.inl_desc] using
      (pushout.inl (j ▷ L) (U ◁ i) ≫= s.fac_left)
  · simpa only [inr_corner_assoc, pushout.inr_desc] using
      (pushout.inr (j ▷ L) (U ◁ i) ≫= s.fac_left)

end Corner

lemma expNis (sc : SimplicialCorner) (W Z : PointedSpaces (k := k))
    (hz : IsNisFibrant Z.right) : IsNisFibrant (pointedExp W Z).right := by
  intro L R i im iw
  have : Mono i := NatTrans.mono_of_mono_app i
  have : Mono W.hom := isTerminalTensorUnit.mono_from _
  constructor
  intro a b s
  obtain ⟨c, hc, hc'⟩ := extendCorner W.hom i sc iw hz (out a) (base Z _)
    (by rw [out_based, comp_base])
  refine ⟨⟨place c hc', ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  apply out_inj
  rw [out_comp, out_place, hc]

section Box
variable {U V L R D D' : Spaces (k := k)}

def boxExt (j : U ⟶ V) (i : L ⟶ R) (T : Spaces (k := k)) : Prop :=
  ∀ (a : V ⊗ L ⟶ T) (b : U ⊗ R ⟶ T), j ▷ L ≫ a = U ◁ i ≫ b →
    ∃ c : V ⊗ R ⟶ T, V ◁ i ≫ c = a ∧ j ▷ R ≫ c = b

open CoefficientShuffle (naturality_first)

@[reassoc] lemma sw₂ (j : D ⟶ D') :
    V ◁ (j ▷ L) ≫ CoefficientShuffle.map V D' L =
      CoefficientShuffle.map V D L ≫ j ▷ (V ⊗ L) := by
  ext <;> rfl

@[reassoc] lemma sw₃ (i : L ⟶ R) :
    V ◁ D ◁ i ≫ CoefficientShuffle.map V D R =
      CoefficientShuffle.map V D L ≫ D ◁ V ◁ i := by
  ext <;> rfl

@[reassoc] lemma switch_twice :
    CoefficientShuffle.map V D L ≫ CoefficientShuffle.map D V L = 𝟙 _ := by
  ext <;> rfl

def rotate (a : V ⊗ L ⟶ (pointedExp W Z).right) : V ⊗ (W.right ⊗ L) ⟶ Z.right :=
  CoefficientShuffle.map _ _ _ ≫ out a

lemma rotate_base (a : V ⊗ L ⟶ (pointedExp W Z).right) :
    V ◁ (W.hom ▷ L) ≫ rotate a = base Z _ := by
  rw [rotate, sw₂_assoc, out_based, comp_base]

lemma rotate_left (j : U ⟶ V) (a : V ⊗ L ⟶ (pointedExp W Z).right) :
    j ▷ (W.right ⊗ L) ≫ rotate a = rotate (j ▷ L ≫ a) := by
  rw [rotate, rotate, reassoc_of% naturality_first j, out_comp]

lemma rotate_right (i : L ⟶ R) (b : V ⊗ R ⟶ (pointedExp W Z).right) :
    V ◁ W.right ◁ i ≫ rotate b = rotate (V ◁ i ≫ b) := by
  rw [rotate, rotate, sw₃_assoc, out_comp]

lemma rotate_inj : Function.Injective (rotate (V := V) (L := L) (W := W) (Z := Z)) := by
  intro a b hab
  apply out_inj
  have e := congrArg (CoefficientShuffle.map W.right V L ≫ ·) hab
  simpa only [rotate, switch_twice_assoc, Category.id_comp] using e

lemma boxExp (j : U ⟶ V) (i : L ⟶ R) (h : boxExt j (corner W.hom i) Z.right) :
    boxExt j i (pointedExp W Z).right := by
  intro a b e
  let B := pushout (W.hom ▷ L) (𝟙_ _ ◁ i)
  let u : W.right ⊗ L ⟶ B := pushout.inl _ _
  let v : (𝟙_ _) ⊗ R ⟶ B := pushout.inr _ _
  have hu : u ≫ corner W.hom i = W.right ◁ i := inl_corner _ _
  have hv : v ≫ corner W.hom i = W.hom ▷ R := inr_corner _ _
  have hp (D : Spaces (k := k)) : IsPushout (D ◁ (W.hom ▷ L)) (D ◁ (𝟙_ _ ◁ i))
      (D ◁ u) (D ◁ v) :=
    (IsPushout.of_hasPushout (W.hom ▷ L) (𝟙_ _ ◁ i)).map (tensorLeft D)
  let d := (hp V).desc (rotate a) (base Z _) (by rw [rotate_base, comp_base])
  have du : V ◁ u ≫ d = rotate a := (hp V).inl_desc _ _ _
  have dv : V ◁ v ≫ d = base Z _ := (hp V).inr_desc _ _ _
  have hd : j ▷ B ≫ d = U ◁ corner W.hom i ≫ rotate b := by
    apply (hp U).hom_ext
    · rw [whisker_exchange_assoc, du, ← MonoidalCategory.whiskerLeft_comp_assoc, hu,
        rotate_left, e, rotate_right]
    · rw [whisker_exchange_assoc, dv, ← MonoidalCategory.whiskerLeft_comp_assoc, hv,
        rotate_base, comp_base]
  obtain ⟨p, hp₁, hp₂⟩ := h d (rotate b) hd
  have pe : V ◁ (W.hom ▷ R) ≫ p = base Z _ := by
    rw [← hv, MonoidalCategory.whiskerLeft_comp_assoc, hp₁, dv]
  have pf : W.hom ▷ (V ⊗ R) ≫ CoefficientShuffle.map W.right V R ≫ p = base Z _ := by
    rw [reassoc_of% naturality_first W.hom, pe, comp_base]
  let f : V ⊗ R ⟶ (pointedExp W Z).right := place (CoefficientShuffle.map W.right V R ≫ p) pf
  have hf : rotate f = p := by
    unfold rotate f
    rw [out_place, switch_twice_assoc]
  refine ⟨f, rotate_inj ?_, rotate_inj ?_⟩
  · rw [← rotate_right, hf, ← hu, MonoidalCategory.whiskerLeft_comp_assoc, hp₁, du]
  · rw [← rotate_left, hf, hp₂]

end Box

section Line
open MotivicFinitePowerCycles
variable (P : SmoothProductSystem k) (H : SmoothScheme k)

lemma coord_ext {T U H : SmoothScheme k} (f g : T ⟶ P.obj U H)
    (h₁ : f ≫ (P.geometry U H).fst = g ≫ (P.geometry U H).fst)
    (h₂ : f ≫ (P.geometry U H).snd = g ≫ (P.geometry U H).snd) : f = g := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (P.geometry U H).iso.hom).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact congrArg (fun f : T ⟶ U => f.left) h₁
  · rw [Category.assoc, Category.assoc]
    exact congrArg (fun f : T ⟶ H => f.left) h₂

abbrev sh (T : Spaces (k := k)) : Spaces (k := k) := (P.tensor.flip.obj H).op ⋙ T

lemma pfst {U V : SmoothScheme k} (f : U ⟶ V) :
    (P.tensor.map f).app H ≫ (P.geometry V H).fst = (P.geometry U H).fst ≫ f := by
  have e := P.map_fst U V H H f (𝟙 H)
  erw [(P.tensor.obj V).map_id, Category.id_comp] at e
  exact e

lemma psnd {U V : SmoothScheme k} (f : U ⟶ V) :
    (P.tensor.map f).app H ≫ (P.geometry V H).snd = (P.geometry U H).snd := by
  have e := P.map_snd U V H H f (𝟙 H)
  erw [(P.tensor.obj V).map_id, Category.id_comp, Category.comp_id] at e
  exact e

def piMap (T : Spaces (k := k)) : T ⟶ sh P H T where
  app U := T.map (P.geometry U.unop H).fst.op
  naturality U V f := by
    change T.map f ≫ T.map _ = T.map _ ≫ T.map ((P.tensor.map f.unop).app H).op
    rw [← T.map_comp, ← T.map_comp, ← op_comp, pfst, op_comp]
    rfl

abbrev rep (H : SmoothScheme k) : Spaces (k := k) :=
  uliftYoneda.{1}.obj H ⋙ Functor.const _

def line (A : StandardSchemes P) : PointedSpaces (k := k) := Under.mk
  (show 𝟙_ (Spaces (k := k)) ⟶ rep (A.affine 1) from
  { app U := { app n := ↾fun _ => ULift.up (unitMap P U.unop ≫ A.zero 1)
               naturality _ _ _ := by rfl }
    naturality U V f := by
      have h : f.unop ≫ unitMap P U.unop = unitMap P V.unop := by
        apply Over.OverMorphism.ext
        change f.unop.left ≫ U.unop.scheme.hom ≫ _ = V.unop.scheme.hom ≫ _
        rw [← Category.assoc, Over.w]
      ext n x
      exact congrArg ULift.up
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.zero 1) h)).symm })

variable {P H} {L R T : Spaces (k := k)}

lemma lift_nat {U V : SmoothScheme k} (f : U ⟶ V) (u : V ⟶ H) :
    productLift P (𝟙 U) (f ≫ u) ≫ (P.tensor.map f).app H = f ≫ productLift P (𝟙 V) u := by
  apply coord_ext P <;> simp only [Category.assoc, pfst, psnd, productLift_fst,
    productLift_snd, ← Category.assoc (productLift _ _ _) (SmoothProductGeometry.fst _),
    Category.id_comp, Category.comp_id]

variable (P H) in
def unc (a : L ⟶ sh P H T) : rep H ⊗ L ⟶ T where
  app U :=
    { app n := ↾fun x =>
          (T.map (productLift P (𝟙 U.unop) x.1.down).op).app n (a.app U |>.app n <| x.2)
      naturality n m f := by
        ext x
        change (T.map (productLift P (𝟙 U.unop) x.1.down).op).app m
          ((a.app U).app m ((L.obj U).map f x.2)) = _
        rw [(a.app U).naturality_apply]
        exact (T.map (productLift P (𝟙 U.unop) x.1.down).op).naturality_apply f _ }
  naturality U V f := by
    ext n x
    have e := NatTrans.congr_app (a.naturality f) n
    have e' : (a.app V).app n ((L.map f).app n x.2) =
        (T.map ((P.tensor.map f.unop).app H).op).app n ((a.app U).app n x.2) :=
      ConcreteCategory.congr_hom e x.2
    change (T.map (productLift P (𝟙 V.unop) (f.unop ≫ x.1.down)).op).app n
        ((a.app V).app n ((L.map f).app n x.2)) = (T.map f).app n
        ((T.map (productLift P (𝟙 U.unop) x.1.down).op).app n ((a.app U).app n x.2))
    rw [e']
    have h := congrArg (fun z => T.map z.op) (lift_nat (P := P) f.unop x.1.down)
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) ((a.app U).app n x.2)

variable (P H) in
def cur (a : rep H ⊗ L ⟶ T) : L ⟶ sh P H T where
  app U :=
    { app n := ↾fun x => (a.app (op (P.obj U.unop H))).app n
        (ULift.up (P.geometry U.unop H).snd, (L.map (P.geometry U.unop H).fst.op).app n x)
      naturality n m f := by
        ext x
        change (a.app (op (P.obj U.unop H))).app m
            (ULift.up (P.geometry U.unop H).snd,
              (L.map (P.geometry U.unop H).fst.op).app m ((L.obj U).map f x)) = _
        rw [(L.map _).naturality_apply]
        exact (a.app (op (P.obj U.unop H))).naturality_apply f
          (show ((rep H ⊗ L).obj (op (P.obj U.unop H))).obj n from
            (ULift.up (P.geometry U.unop H).snd, (L.map (P.geometry U.unop H).fst.op).app n x)) }
  naturality U V f := by
    ext n x
    let g := (P.tensor.map f.unop).app H
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality g.op) n)
      (show ((rep H ⊗ L).obj (op (P.obj U.unop H))).obj n from
        (ULift.up (P.geometry U.unop H).snd, (L.map (P.geometry U.unop H).fst.op).app n x))
    have ee : (L.map g.op).app n ((L.map (P.geometry U.unop H).fst.op).app n x) =
        (L.map (P.geometry V.unop H).fst.op).app n ((L.map f).app n x) := by
      have h := congrArg (fun z => L.map z.op) (pfst P H f.unop)
      rw [op_comp, op_comp, L.map_comp, L.map_comp] at h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
    change (a.app (op (P.obj V.unop H))).app n
      (ULift.up (g ≫ (P.geometry U.unop H).snd),
        (L.map g.op).app n ((L.map (P.geometry U.unop H).fst.op).app n x)) = _ at e
    rw [ee, show g ≫ _ = _ from psnd P H f.unop] at e
    exact e

lemma unc_cur (a : rep H ⊗ L ⟶ T) : unc P H (cur P H a) = a := by
  ext U n x
  let g := productLift P (𝟙 U.unop) x.1.down
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality g.op) n)
    (show ((rep H ⊗ L).obj (op (P.obj U.unop H))).obj n from
      (ULift.up (P.geometry U.unop H).snd, (L.map (P.geometry U.unop H).fst.op).app n x.2))
  have ee : (L.map g.op).app n ((L.map (P.geometry U.unop H).fst.op).app n x.2) = x.2 := by
    have h := congrArg (fun z => L.map z.op) (productLift_fst P (𝟙 U.unop) x.1.down)
    rw [op_comp, L.map_comp, op_id, L.map_id] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x.2
  change (a.app U).app n (ULift.up (g ≫ (P.geometry U.unop H).snd),
    (L.map g.op).app n ((L.map (P.geometry U.unop H).fst.op).app n x.2)) = _ at e
  rw [ee, show g ≫ _ = _ from productLift_snd P (𝟙 U.unop) x.1.down] at e
  exact e.symm

lemma cur_unc (a : L ⟶ sh P H T) : cur P H (unc P H a) = a := by
  ext U n x
  let f := (P.geometry U.unop H).fst
  let g := (P.geometry U.unop H).snd
  let t := productLift P (𝟙 (P.obj U.unop H)) g
  have he : t ≫ (P.tensor.map f).app H = 𝟙 _ := by
    apply coord_ext P
    · rw [Category.assoc, pfst, ← Category.assoc, Category.id_comp]
      unfold t
      rw [productLift_fst, Category.id_comp]
    · rw [Category.assoc, psnd, Category.id_comp]
      exact productLift_snd _ _ _
  have e : (a.app (op (P.obj U.unop H))).app n ((L.map f.op).app n x) =
      (T.map ((P.tensor.map f).app H).op).app n ((a.app U).app n x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f.op) n) x
  change (T.map t.op).app n ((a.app (op (P.obj U.unop H))).app n ((L.map f.op).app n x)) = _
  rw [e]
  have h := congrArg (fun z => T.map z.op) he
  erw [op_comp, T.map_comp, op_id, T.map_id] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) ((a.app U).app n x)

lemma unc_natural (i : L ⟶ R) (a : R ⟶ sh P H T) : unc P H (i ≫ a) = rep H ◁ i ≫ unc P H a := by
  ext; rfl

lemma unc_inj : Function.Injective (unc (L := L) (T := T) P H) := by
  intro a b h
  rw [← cur_unc a, h, cur_unc]

lemma unc_pi : unc P H (piMap P H T) = snd _ _ := by
  ext U n x
  have h := congrArg (fun z => T.map z.op) (productLift_fst P (𝟙 U.unop) x.1.down)
  erw [op_comp, T.map_comp, op_id, T.map_id] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x.2

variable {A : StandardSchemes P}

abbrev origin (A : StandardSchemes P) : 𝟙_ (Spaces (k := k)) ⟶ rep (A.affine 1) :=
  (line P A).hom

instance origin_mono (A : StandardSchemes P) : Mono (origin A) :=
  isTerminalTensorUnit.mono_from _

def atZero (A : StandardSchemes P) (T : Spaces (k := k)) : sh P (A.affine 1) T ⟶ T :=
  (λ_ _).inv ≫ (origin A ▷ _) ≫ unc P (A.affine 1) (𝟙 _)

lemma atZero_spec (a : L ⟶ sh P (A.affine 1) T) :
    origin A ▷ L ≫ unc P (A.affine 1) a = (λ_ L).hom ≫ a ≫ atZero A T := by
  unfold atZero
  rw [leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← unc_natural, Category.comp_id]

lemma pi_zero (A : StandardSchemes P) (T : Spaces (k := k)) :
    piMap P (A.affine 1) T ≫ atZero A T = 𝟙 _ := by
  apply (cancel_epi (λ_ T).hom).mp
  rw [← atZero_spec, unc_pi]
  ext; rfl

lemma line_RLP (A : StandardSchemes P) (T : Spaces (k := k)) (i : L ⟶ R) :
    HasLiftingProperty i (atZero A T) ↔ boxExt (origin A) i T := by
  constructor
  · intro hi a b hab
    have e : CommSq (cur P (A.affine 1) a) i (atZero A T) ((λ_ R).inv ≫ b) := by
      constructor
      apply (cancel_epi (λ_ L).hom).mp
      rw [← atZero_spec, unc_cur, hab, leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]
    refine ⟨unc P (A.affine 1) e.lift, ?_, ?_⟩
    · rw [← unc_natural, e.fac_left, unc_cur]
    · rw [atZero_spec, e.fac_right, Iso.hom_inv_id_assoc]
  · intro he
    constructor
    intro a b e
    obtain ⟨d, hd, hd'⟩ := he (unc P (A.affine 1) a) ((λ_ R).hom ≫ b) (by
      rw [atZero_spec, e.w, leftUnitor_naturality_assoc])
    refine ⟨⟨cur P (A.affine 1) d, ?_, ?_⟩⟩
    · apply unc_inj
      rw [unc_natural, unc_cur, hd]
    · apply (cancel_epi (λ_ R).hom).mp
      rw [← atZero_spec, unc_cur, hd']

end Line

/- A split injective fibration whose section is a weak equivalence on every object. -/
def SplitCriterion (k : Type) [Field k] : Prop :=
  ∀ {X Y : Spaces (k := k)} (r : Y ⟶ X) (s : X ⟶ Y), s ≫ r = 𝟙 X →
    (∀ {L R : Spaces (k := k)} (i : L ⟶ R) [Mono i],
      NisWeakEquivalence i → HasLiftingProperty i r) →
    ((∀ U, WeakEquivalence (s.app U)) ↔
      ∀ {L R : Spaces (k := k)} (i : L ⟶ R) [Mono i], HasLiftingProperty i r)

theorem lineCriterion (sc : SimplicialCorner) (lc : SplitCriterion k)
    (A : StandardSchemes P) (T : Spaces (k := k)) (h : IsNisFibrant T) :
    (∀ U : SmoothScheme k, WeakEquivalence (T.map (P.geometry U (A.affine 1)).fst.op)) ↔
      ∀ {L R : Spaces (k := k)} (i : L ⟶ R) [Mono i], boxExt (origin A) i T := by
  have e := lc _ _ (pi_zero A T) (fun i _ hi => (line_RLP A T i).mpr
    (extendCorner (origin A) i sc hi h))
  constructor
  · intro ha L R i mi
    exact (line_RLP A T i).mp (e.mp (fun U => ha U.unop) i)
  · intro ha U
    exact e.mpr (fun i _ => (line_RLP A T i).mpr (ha i)) (op U)

theorem expFibrantOf (sc : SimplicialCorner) (lc : SplitCriterion k)
    (W Z : PointedSpaces (k := k)) (h : IsMotivicFibrant A Z.right) :
    IsMotivicFibrant A (pointedExp W Z).right := by
  have hz := expNis sc W Z h.1
  refine ⟨hz, (lineCriterion sc lc A _ hz).mpr ?_⟩
  intro L R i mi
  have : Mono W.hom := isTerminalTensorUnit.mono_from _
  have := corner_mono W.hom i
  exact boxExp _ _ ((lineCriterion sc lc A _ h.1).mp h.2 (corner W.hom i))

section Cylinder
open scoped Simplicial
abbrev seg : SSet.{1} := SSet.stdSimplex.obj ⦋1⦌
abbrev ends : SSet.{1} := (Functor.const _).obj (ULift.{1} Bool)

def vertex (b : Bool) : 𝟙_ SSet.{1} ⟶ seg :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm (if b then 1 else 0))

def endpoints : ends ⟶ seg where
  app n := ↾fun x => (vertex x.down).app n PUnit.unit
  naturality n m f := by
    ext x
    exact (vertex x.down).naturality_apply f PUnit.unit

lemma end_mono : Mono endpoints := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ endpoints ?_
  intro n
  rw [mono_iff_injective]
  rintro ⟨b⟩ ⟨c⟩ h
  have e := congrArg (fun x : (SSet.stdSimplex.obj ⦋1⦌ : SSet.{1}).obj (op ⦋n.unop.len⦌) => x 0) h
  cases b <;> cases c <;> try rfl
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) e)
  · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) e)

abbrev segS (k : Type) [Field k] := constS k seg
abbrev endsS (k : Type) [Field k] := constS k ends
abbrev endMap (k : Type) [Field k] : endsS k ⟶ segS k := (Functor.const _).map endpoints
abbrev vert (k : Type) [Field k] (b : Bool) : 𝟙_ (Spaces (k := k)) ⟶ segS k :=
  (Functor.const _).map (vertex b)

instance endMap_mono : Mono (endMap k) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ (endMap k) ?_
  intro U
  exact end_mono

variable {X Y : Spaces (k := k)}

def facePair (a b : X ⟶ Y) : endsS k ⊗ X ⟶ Y where
  app U :=
    { app n := ↾fun x => if x.1.down then (b.app U).app n x.2 else (a.app U).app n x.2
      naturality n m f := by
        ext x
        rcases x with ⟨⟨_ | _⟩, y⟩
        · exact (a.app U).naturality_apply f y
        · exact (b.app U).naturality_apply f y }
  naturality U V f := by
    ext n x
    rcases x with ⟨⟨_ | _⟩, y⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) n) y
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality f) n) y

def pickFace (k : Type) [Field k] (b : Bool) : 𝟙_ (Spaces (k := k)) ⟶ endsS k where
  app U := { app n := ↾fun _ => ULift.up b, naturality _ _ _ := by rfl }
  naturality _ _ _ := by rfl

@[reassoc] lemma facePair_left (a b : X ⟶ Y) :
    pickFace k false ▷ X ≫ facePair a b = snd _ _ ≫ a := by
  ext; rfl
@[reassoc] lemma facePair_right (a b : X ⟶ Y) :
    pickFace k true ▷ X ≫ facePair a b = snd _ _ ≫ b := by
  ext; rfl

lemma face_ext {a b : endsS k ⊗ X ⟶ Y}
    (e₀ : pickFace k false ▷ X ≫ a = pickFace k false ▷ X ≫ b)
    (e₁ : pickFace k true ▷ X ≫ a = pickFace k true ▷ X ≫ b) : a = b := by
  ext U n x
  rcases x with ⟨⟨_ | _⟩, y⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e₀ U) n)
      (show ((𝟙_ (Spaces (k := k)) ⊗ X).obj U).obj n from (PUnit.unit, y))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e₁ U) n)
      (show ((𝟙_ (Spaces (k := k)) ⊗ X).obj U).obj n from (PUnit.unit, y))

lemma splitHomotopy (r : Y ⟶ X) (s : X ⟶ Y) (e : s ≫ r = 𝟙 _)
    (hr : HasLiftingProperty (corner (endMap k) s) r) :
    ∃ H : segS k ⊗ Y ⟶ Y, vert k false ▷ Y ≫ H = snd _ _ ≫ r ≫ s ∧
      vert k true ▷ Y ≫ H = snd _ _ ∧ H ≫ r = snd _ _ ≫ r := by
  let b := facePair (r ≫ s) (𝟙 Y)
  have e₁ : endMap k ▷ X ≫ snd _ _ ≫ s = endsS k ◁ s ≫ b := by
    unfold b
    apply face_ext <;> rw [← whisker_exchange_assoc] <;>
      simp only [whiskerRight_snd_assoc, facePair_left, facePair_right,
        whiskerLeft_snd_assoc, Category.comp_id]
    · rw [← Category.assoc s, e, Category.id_comp]
    · rw [whiskerLeft_snd]
  let d := pushout.desc (snd (segS k) X ≫ s) b e₁
  have h : CommSq d (corner (endMap k) s) r (snd (segS k) Y ≫ r) := by
    constructor
    unfold d
    apply pushout.hom_ext
    · simp [inl_corner_assoc, e]
    · rw [pushout.inr_desc_assoc, inr_corner_assoc]
      unfold b
      apply face_ext <;> simp [facePair_left_assoc, facePair_right_assoc, e]
  have hd : endMap k ▷ Y ≫ h.lift = b := by
    simpa only [d, inr_corner_assoc, pushout.inr_desc] using
      (pushout.inr (endMap k ▷ X) (endsS k ◁ s) ≫= h.fac_left)
  refine ⟨h.lift, ?_, ?_, h.fac_right⟩
  · rw [show vert k false = pickFace k false ≫ endMap k from rfl, comp_whiskerRight_assoc, hd]
    exact facePair_left _ _
  · rw [show vert k true = pickFace k true ≫ endMap k from rfl, comp_whiskerRight_assoc, hd]
    unfold b
    rw [facePair_right, Category.comp_id]

lemma liftWithHomotopy {L R : Spaces (k := k)} (r : Y ⟶ X) (s : X ⟶ Y)
    (e : s ≫ r = 𝟙 _) (i : L ⟶ R) (hr : HasLiftingProperty (corner i (vert k false)) r)
    (H : segS k ⊗ Y ⟶ Y) (h₀ : vert k false ▷ Y ≫ H = snd _ _ ≫ r ≫ s)
    (h₁ : vert k true ▷ Y ≫ H = snd _ _) (hp : H ≫ r = snd _ _ ≫ r) :
    HasLiftingProperty i r := by
  constructor
  intro a b sq
  let f := fst R (𝟙_ _) ≫ b ≫ s
  let g := (β_ L (segS k)).hom ≫ segS k ◁ a ≫ H
  have eg (t : Bool) : L ◁ vert k t ≫ g =
      (β_ L (𝟙_ _)).hom ≫ (𝟙_ _) ◁ a ≫ vert k t ▷ Y ≫ H := by
    ext; rfl
  have hfg : i ▷ (𝟙_ _) ≫ f = L ◁ vert k false ≫ g := by
    unfold f
    rw [eg, h₀, whiskerRight_fst_assoc, whiskerLeft_snd_assoc,
      braiding_hom_snd_assoc, sq.w_assoc]
  let d := pushout.desc f g hfg
  have z : CommSq d (corner i (vert k false)) r (fst R (segS k) ≫ b) := by
    constructor
    unfold d
    apply pushout.hom_ext
    · simp [inl_corner_assoc, f, e]
    · simp [inr_corner_assoc, g, hp, sq.w]
  have hzi : i ▷ segS k ≫ z.lift = g := by
    simpa only [d, inr_corner_assoc, pushout.inr_desc] using
      (pushout.inr (i ▷ 𝟙_ _) (L ◁ vert k false) ≫= z.fac_left)
  refine ⟨⟨(ρ_ R).inv ≫ R ◁ vert k true ≫ z.lift, ?_, ?_⟩⟩
  · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hzi, eg, h₁]
    simp
  · rw [Category.assoc, Category.assoc, z.fac_right]
    simp

end Cylinder

/- Stability under the filtered colimits used in a point fibre. -/
def FilteredLaw : Prop :=
  ∀ {J : Type 1} [Category.{0} J] [IsFiltered J]
    [HasColimitsOfShape J SSet.{1}] {F G : J ⥤ SSet.{1}} (f : F ⟶ G),
    (∀ j, WeakEquivalence (f.app j)) → WeakEquivalence (colim.map f)

/- Weak equivalence of a section with a simplicial homotopy inverse. -/
def RetractLaw : Prop :=
  ∀ {X Y : SSet.{1}} (r : Y ⟶ X) (s : X ⟶ Y), s ≫ r = 𝟙 _ →
    ∀ H : Y ⊗ seg ⟶ Y, SSet.ι₀ ≫ H = r ≫ s → SSet.ι₁ ≫ H = 𝟙 _ → WeakEquivalence s

lemma vertex_weak (ht : RetractLaw) : WeakEquivalence (vertex false) := by
  let H := SSet.stdSimplex.homotopyConstFirstId.{1} 1
  exact ht (isTerminalTensorUnit.from seg) _ (isTerminalTensorUnit.hom_ext _ _) H.h H.h₀ H.h₁

lemma nis_of_objectwise {X Y : Spaces (k := k)} (hc : FilteredLaw) (s : X ⟶ Y)
    (h : ∀ U, WeakEquivalence (s.app U)) : NisWeakEquivalence s := by
  intro x
  exact hc (Functor.whiskerLeft (Functor.Elements.π x.fiber).op s) (fun j => h _)

lemma splitOf (sc : SimplicialCorner) (hc : FilteredLaw) (ht : RetractLaw) :
    SplitCriterion k := by
  intro X Y r s e hr
  have ms : Mono s := ⟨fun f g h => by
    simpa only [Category.assoc, e, Category.comp_id] using (h =≫ r)⟩
  have : Mono (corner (endMap k) s) := corner_mono _ _
  constructor
  · intro hs L R i mi
    have : Mono (vert k false) := isTerminalTensorUnit.mono_from _
    have := corner_mono i (vert k false)
    have hw := nis_of_objectwise hc (vert k false) (fun _ => vertex_weak ht)
    obtain ⟨H, h₀, h₁, hp⟩ := splitHomotopy r s e
      (hr _ (corner_weak _ _ sc (nis_of_objectwise hc s hs)))
    exact liftWithHomotopy r s e i (hr _ (corner_weak _ _ sc hw)) H h₀ h₁ hp
  · intro hh U
    obtain ⟨H, h₀, h₁, _⟩ := splitHomotopy r s e (hh _)
    refine ht (r.app U) (s.app U) (NatTrans.congr_app e U)
      ((β_ (Y.obj U) seg).hom ≫ H.app U) ?_ ?_
    · have h := NatTrans.congr_app ((λ_ Y).inv ≫= h₀) U
      exact h
    · have h := NatTrans.congr_app ((λ_ Y).inv ≫= h₁) U
      exact h

theorem retractLaw : RetractLaw := by
  intro X Y r s e H h₀ h₁
  have h := SSet.Realization.realizingHomotopic (r ≫ s) (𝟙 Y) H h₀ h₁
  rw [Functor.map_comp, SSet.toTop.map_id] at h
  refine IsWeakHomotopyEquivalence.ofEquiv
    { toFun := (SSet.toTop.map s).hom
      invFun := (SSet.toTop.map r).hom
      left_inv := ?_
      right_inv := h }
  have hs : SSet.toTop.map s ≫ SSet.toTop.map r = 𝟙 _ := by
    rw [← Functor.map_comp, e, SSet.toTop.map_id]
  rw [show (SSet.toTop.map r).hom.comp (SSet.toTop.map s).hom = ContinuousMap.id _ from
    congrArg (fun f => f.hom) hs]

theorem cornerLaw : SimplicialCorner := by
  intro U V L R B j i _ hi l r hp a hl
  have tensorWeak (T : SSet.{1}) : WeakEquivalence (T ◁ i) := by
    rw [← id_tensorHom]
    refine SSet.weakEquivalence_tensorHom ?_ hi
    unfold WeakEquivalence
    rw [SSet.toTop.map_id]
    exact IsWeakHomotopyEquivalence.ofEquiv (.refl (SSet.toTop.obj T))
  have : Mono (U ◁ i) := (tensorLeft U).map_mono i
  obtain ⟨e, he⟩ := realizesEquiv_of_pushout hp.flip (tensorWeak U)
  have hw : IsWeakHomotopyEquivalence (TopCat.ofHom e.invFun ≫ SSet.toTop.map (V ◁ i)) :=
    (IsWeakHomotopyEquivalence.comp_weak_iff _ (tensorWeak V)).mpr (.ofEquiv e.symm)
  refine (IsWeakHomotopyEquivalence.homotopic_iff ?_).mpr hw
  rw [← hl, Functor.map_comp]
  have h := (ContinuousMap.Homotopic.refl (SSet.toTop.map a).hom).comp e.right_inv
  rw [he] at h
  exact h.symm

theorem localizationOf (sc : SimplicialCorner) (hc : FilteredLaw)
    (W : PointedSpaces (k := k)) : SmashLocalizationSource A W := by
  have lc : SplitCriterion k := splitOf sc hc retractLaw
  intro X Y f hf
  refine Localization.inverts (motivicQ A) (motivicWeakMaps A) (smashMap f (𝟙 W)) ?_
  intro Z hZ
  exact SSet.weakEquivalence_of_iso_square _ _ _ _ (adjNat f W Z)
    (hf _ (expFibrantOf sc lc W Z hZ))

theorem filteredLaw : FilteredLaw := fun f h => RealPoint.realization_filtered f h

end SmashProof

public section

/-- Smashing with a pointed space preserves motivic weak equivalences: over a perfect field $k$, for
the given standard schemes `A` and every pointed motivic space $W$, the functor $X ↦ X ∧ W$ followed
by localization to the motivic homotopy category inverts motivic weak equivalences
(`SmashLocalizationSource A W`). -/
theorem nativeSmashLocalization [PerfectField k] (W : PointedSpaces (k := k)) :
    SmashLocalizationSource A W := by
  exact SmashProof.localizationOf SmashProof.cornerLaw SmashProof.filteredLaw W

end

end WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted
