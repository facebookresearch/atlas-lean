/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedDGModuli
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import MathlibExt.CategoryTheory.Enriched.OfObjectFunction
import MathlibExt.CategoryTheory.DGQuasiEquivalenceSpan
import MathlibExt.AlgebraicTopology.QuasicategoricalHomotopyLimit
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws

/-!
# Quasi-equivalence invariance of DG mapping spaces

The latching maps of a DG frame only test small targets. To lift a boundary in a large
category, restrict to the objects of its faces and one preimage of each object below it.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory Limits Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open scoped Simplicial

namespace MathlibExt.AlgebraicGeometry.DerivedDGModuli

universe u

variable {k : Type u} [CommRing k]

private lemma trivial {E B : DGCat k} (p : E ⟶ B)
    (hp : EnrichedFunctor.IsQuasiFullyFaithful p) (ho : Function.Surjective p.obj)
    (hm : ∀ x y n, Function.Surjective ((p.map x y).f n)) : IsTrivialFibration p := by
  have := hp.full_mapDGHomotopyCategory
  have := hp.faithful_mapDGHomotopyCategory
  refine ⟨⟨hm, ?_⟩,
    (EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj p).mpr
      ⟨hp, ⟨?_⟩⟩⟩
  · rintro x ⟨y⟩ e
    obtain ⟨z, rfl⟩ := ho y
    refine ⟨DGHomotopyCategory.of k z, p.mapDGHomotopyCategory.preimageIso e, rfl, ?_⟩
    apply Iso.ext
    change p.mapDGHomotopyCategory.map (p.mapDGHomotopyCategory.preimage e.hom) ≫ 𝟙 _ = _
    rw [Category.comp_id, Functor.map_preimage]
  · rintro ⟨y⟩
    obtain ⟨z, rfl⟩ := ho y
    exact ⟨DGHomotopyCategory.of k z, ⟨Iso.refl _⟩⟩

section Image

variable {D : Type (u + 1)} [DGCategory k D] {I : Type u} (d : I → D)

private def inclObj (x : Shrink.{u} (Set.range d)) : D := ((equivShrink _).symm x).val

private lemma inclObj_inj : Function.Injective (inclObj d) :=
  Subtype.val_injective.comp (equivShrink _).symm.injective

private def fullImage (k : Type u) [CommRing k] {D : Type (u + 1)} [DGCategory k D]
    {I : Type u} (d : I → D) : DGCat k :=
  { carrier := Shrink.{u} (Set.range d)
    dg := EnrichedCategory.ofObjectFunction (V := Cochains k) (inclObj d) }

private def incl : EnrichedFunctor (Cochains k) (fullImage k d) D where
  obj := inclObj d
  map _ _ := 𝟙 _
  map_comp X Y Z := by
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl

private lemma cancel_incl {A : DGCat k} {f g : A ⟶ fullImage k d}
    (h : f.comp (Cochains k) (incl d) = g.comp (Cochains k) (incl d)) : f = g := by
  obtain ⟨a, f, hf, hf'⟩ := f
  obtain ⟨b, g, hg, hg'⟩ := g
  obtain rfl : a = b := funext fun x => inclObj_inj d
    (congrArg (fun F => F.obj x) h)
  have hm := (EnrichedFunctor.mk.inj h).2
  have eq := eq_of_heq hm
  have : f = g := by
    funext x y
    simpa [incl] using congrFun (congrFun eq x) y
  subst g
  rfl

private lemma factor {A : DGCat k} (f : EnrichedFunctor (Cochains k) A D)
    (h : ∀ x, f.obj x ∈ Set.range d) :
    ∃ g : A ⟶ fullImage k d, g.comp (Cochains k) (incl d) = f := by
  obtain ⟨a, he⟩ : ∃ a : A → fullImage k d, f.obj = inclObj d ∘ a := by
    refine ⟨fun x => equivShrink.{u} (Set.range d) ⟨f.obj x, h x⟩, ?_⟩
    funext x
    simp [inclObj]
  clear h
  obtain ⟨b, m, hi, hc⟩ := f
  change b = _ at he
  subst b
  refine ⟨⟨a, m, hi, hc⟩, ?_⟩
  refine EnrichedFunctor.ext (Cochains k) (fun _ => rfl) ?_
  intro x y
  change (m x y ≫ 𝟙 _) ≫ 𝟙 _ = m x y
  rw [Category.comp_id, Category.comp_id]

end Image

variable {E B : Type (u + 1)} [DGCategory k E] [DGCategory k B]
  {T : DGCat k} (R : DGFrame k T) (p : EnrichedFunctor (Cochains k) E B)
  (hp : p.IsQuasiFullyFaithful) (ho : Function.Surjective p.obj)
  (hm : ∀ x y n, Function.Surjective ((p.map x y).f n))

include hp hm in
private lemma restrictMap {I J : Type u} (e : I → E) (b : J → B)
    (hs : ∀ i, p.obj (e i) ∈ Set.range b) (ht : ∀ j, ∃ i, p.obj (e i) = b j) :
    ∃ q : fullImage k e ⟶ fullImage k b, IsTrivialFibration q ∧
      q.comp (Cochains k) (incl b) = (incl e).comp (Cochains k) p := by
  obtain ⟨q, eq⟩ := factor b ((incl e).comp (Cochains k) p) (by
    intro x
    obtain ⟨i, hi⟩ := ((equivShrink (Set.range e)).symm x).property
    change p.obj (inclObj e x) ∈ _
    change e i = inclObj e x at hi
    rw [← hi]
    exact hs i)
  refine ⟨q, trivial q ?_ ?_ ?_, eq⟩
  · rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
    intro x y n
    have h : IsIso (HomologicalComplex.homologyMap
        (((incl e).comp (Cochains k) p).map x y) n) := by
      simpa [incl] using hp.isIso_homologyMap (inclObj e x) (inclObj e y) n
    rw [← eq] at h
    simpa [incl] using h
  · intro y
    obtain ⟨j, hj⟩ := ((equivShrink (Set.range b)).symm y).property
    obtain ⟨i, hi⟩ := ht j
    let x : fullImage k e := equivShrink.{u} (Set.range e) ⟨e i, i, rfl⟩
    refine ⟨x, inclObj_inj b ?_⟩
    change (q.comp (Cochains k) (incl b)).obj x = inclObj b y
    rw [eq]
    change b j = inclObj b y at hj
    simpa [incl, x, inclObj] using hi.trans hj
  · intro x y n
    have h : Function.Surjective ((((incl e).comp (Cochains k) p).map x y).f n) := by
      exact hm (inclObj e x) (inclObj e y) n
    rw [← eq] at h
    exact h

include hp ho hm in
private lemma liftFaces {n : SimplexCategory}
    (b : EnrichedFunctor (Cochains k) (R.diagram.obj n) B)
    (a : ∀ j : LatchingIndex n, EnrichedFunctor (Cochains k) (R.diagram.obj j.obj.left) E)
    (ha : ∀ {i j : LatchingIndex n} (f : i ⟶ j),
      (R.diagram.map f.hom.left).comp (Cochains k) (a j) = a i)
    (hs : ∀ j, (a j).comp (Cochains k) p = (R.diagram.map j.obj.hom).comp (Cochains k) b) :
    ∃ l : EnrichedFunctor (Cochains k) (R.diagram.obj n) E,
      (∀ j, (R.diagram.map j.obj.hom).comp (Cochains k) l = a j) ∧ l.comp (Cochains k) p = b := by
  let e : (Σ j : LatchingIndex n, R.diagram.obj j.obj.left) ⊕ R.diagram.obj n → E :=
    Sum.elim (fun z => (a z.1).obj z.2) (fun x => (ho (b.obj x)).choose)
  obtain ⟨q, hq, comm⟩ := restrictMap p hp hm e b.obj (by
    rintro (⟨j, x⟩ | x)
    · exact ⟨(R.diagram.map j.obj.hom).obj x, congrArg (fun F => F.obj x) (hs j).symm⟩
    · exact ⟨x, (ho (b.obj x)).choose_spec.symm⟩)
    (fun x => ⟨.inr x, (ho (b.obj x)).choose_spec⟩)
  obtain ⟨b', hb⟩ := factor b.obj b (fun x => ⟨x, rfl⟩)
  choose a' ha' using fun j => factor e (A := R.diagram.obj j.obj.left) (a j)
    (fun x => ⟨.inl ⟨j, x⟩, rfl⟩)
  let c : Cocone (latchingDiagram R.diagram n) := {
    pt := fullImage k e
    ι.app := a'
    ι.naturality := fun i j f => by
      rw [Functor.const_obj_map]
      change _ = (a' i : R.diagram.obj i.obj.left ⟶ fullImage k e) ≫ 𝟙 _
      rw [Category.comp_id]
      apply cancel_incl
      change ((R.diagram.map f.hom.left).comp (Cochains k) (a' j)).comp _ _ = _
      rw [EnrichedFunctor.comp_assoc, ha', ha', ha] }
  let L := (R.latching n).isColimit
  obtain ⟨l, hl, hl'⟩ := R.reedy_cofibrant n _ _ q hq (L.desc c) b' (by
    apply L.hom_ext
    intro j
    rw [L.fac_assoc, L.fac_assoc]
    apply cancel_incl
    change ((a' j).comp (Cochains k) q).comp _ _ =
      ((R.diagram.map j.obj.hom).comp (Cochains k) b').comp _ _
    rw [EnrichedFunctor.comp_assoc, comm, ← EnrichedFunctor.comp_assoc, ha',
      EnrichedFunctor.comp_assoc, hb, hs])
  refine ⟨l.comp (Cochains k) (incl e), ?_, ?_⟩
  · intro j
    have h : R.diagram.map j.obj.hom ≫ l = a' j := by
      have w := congrArg (fun f => (R.latching n).cocone.ι.app j ≫ f) hl
      rw [L.fac_assoc, L.fac] at w
      exact w
    rw [← EnrichedFunctor.comp_assoc]
    exact (congrArg (fun f => EnrichedFunctor.comp (Cochains k) f (incl e)) h).trans (ha' j)
  · rw [EnrichedFunctor.comp_assoc, ← comm, ← EnrichedFunctor.comp_assoc]
    exact (congrArg (fun f => EnrichedFunctor.comp (Cochains k) f (incl b.obj)) hl').trans hb

open SSet

private def faceMap {n : ℕ} (j : LatchingIndex ⦋n⦌) :
    stdSimplex.obj j.obj.left ⟶ (∂Δ[n] : SSet.{u}) :=
  yonedaEquiv.symm ⟨yonedaEquiv (stdSimplex.map j.obj.hom), by
    rw [boundary_obj_eq_univ _ _ j.property.1]
    trivial⟩

private lemma faceMap_ι {n : ℕ} (j : LatchingIndex ⦋n⦌) :
    faceMap.{u} j ≫ ∂Δ[n].ι = stdSimplex.map j.obj.hom := by
  rw [faceMap, yonedaEquiv_symm_comp]
  exact yonedaEquiv.symm_apply_apply _

include hp ho hm in
/-- Postcomposition along a quasi-fully faithful DG functor surjective on objects and
in every degree of each Hom complex lifts against every simplicial monomorphism. -/
public theorem dgMappingMap_rlp_monomorphisms :
    (MorphismProperty.monomorphisms _).rlp (dgMappingMap R p) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  obtain ⟨l, hl, hl'⟩ := liftFaces R p hp ho hm (n := ⦋n⦌) (yonedaEquiv b)
      (fun j => yonedaEquiv (faceMap j ≫ a)) (by
    intro i j f
    change (dgMapping R E).map f.hom.left.op (yonedaEquiv _) = _
    have he : stdSimplex.map f.hom.left ≫ faceMap.{u + 1} j = faceMap i := by
      rw [← cancel_mono ∂Δ[n].ι, Category.assoc, faceMap_ι, faceMap_ι, ← Functor.map_comp,
        Over.w]
    rw [yonedaEquiv_naturality, ← Category.assoc, he]) (by
    intro j
    change (dgMappingMap R p).app _ (yonedaEquiv _) =
      (dgMapping R B).map j.obj.hom.op (yonedaEquiv b)
    rw [← yonedaEquiv_comp, Category.assoc, sq.w, ← Category.assoc, faceMap_ι,
      yonedaEquiv_naturality])
  refine ⟨⟨SSet.yonedaEquiv.symm (show (dgMapping R E) _⦋n⦌ from l), ?_, ?_⟩⟩
  · cases n with
    | zero => exact boundary.hom_ext₀
    | succ m =>
      apply boundary.hom_ext
      intro i
      let j : LatchingIndex ⦋m + 1⦌ := ⟨Over.mk (SimplexCategory.δ i), Nat.lt_succ_self m,
        (SimplexCategory.mono_iff_injective (f := SimplexCategory.δ i)).mp inferInstance⟩
      have hj : boundary.ι i = faceMap.{u + 1} j := by
        rw [← cancel_mono ∂Δ[m + 1].ι, boundary.ι_ι, faceMap_ι]
        rfl
      rw [hj, ← Category.assoc, faceMap_ι, SSet.yonedaEquiv_symm_naturality_left]
      exact (congrArg (yonedaEquiv (X := dgMapping R E) (n := j.obj.left)).symm (hl j)).trans
        (yonedaEquiv.symm_apply_apply _)
  · rw [yonedaEquiv_symm_comp]
    exact (congrArg (yonedaEquiv (X := dgMapping R B) (n := ⦋n⦌)).symm hl').trans
      (yonedaEquiv.symm_apply_apply _)

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted

private lemma weak_of_span {X Y Z : SSet.{u}} (p : Z ⟶ X) (q : Z ⟶ Y) (s : X ⟶ Z)
    (hs : s ≫ p = 𝟙 X) (hp : (MorphismProperty.monomorphisms _).rlp p)
    (hq : (MorphismProperty.monomorphisms _).rlp q) : WeakEquivalence (s ≫ q) := by
  unfold WeakEquivalence
  rw [toTop.map_comp, IsWeakHomotopyEquivalence.comp_weak_iff (toTop.map q) (weak_of_rlp hq),
    ← IsWeakHomotopyEquivalence.comp_weak_iff (toTop.map p) (weak_of_rlp hp), ← toTop.map_comp, hs]
  exact weak_of_rlp (MorphismProperty.rlp_of_isIso _ _)

/-- A quasi-equivalence between large DG categories induces a geometric weak equivalence
on the simplicial sets of maps out of any DG frame. -/
public theorem quasiEquivalence_weakEquivalence_dgMappingMap (h : p.IsQuasiEquivalence) :
    WeakEquivalence (dgMappingMap R p) := by
  obtain ⟨U, hU, a, b, s, ha, hb, ha₁, ha₂, ha₃, hb₁, hb₂, hb₃⟩ :=
    MathlibExt.CategoryTheory.DGQuasiEquivalenceSpan.exists_span p h
  have hsa : dgMappingMap R s ≫ dgMappingMap R a = 𝟙 _ := by
    ext n g
    change (g.comp (Cochains k) s).comp (Cochains k) a = g
    rw [EnrichedFunctor.comp_assoc, ha, EnrichedFunctor.comp_id]
  have hsb : dgMappingMap R s ≫ dgMappingMap R b = dgMappingMap R p := by
    ext n g
    exact (EnrichedFunctor.comp_assoc g s b).trans (congrArg (g.comp (Cochains k)) hb)
  rw [← hsb]
  exact weak_of_span _ _ _ hsa (dgMappingMap_rlp_monomorphisms R a ha₁ ha₂ ha₃)
    (dgMappingMap_rlp_monomorphisms R b hb₁ hb₂ hb₃)

end MathlibExt.AlgebraicGeometry.DerivedDGModuli

open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli

universe u

/-- The actual perfect realization induces the native derived DG mapping-space comparison. -/
public theorem dg_moduli_native_perfect_comparison (k : Type u) [CommRing k]
    (T : DGCat k) (R : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (P : StrictPerfectSystem N S) (A : SAlg k) :
  WeakEquivalence (nativePerfComparison R P A) :=
  quasiEquivalence_weakEquivalence_dgMappingMap R _ (P.quasiEquivalence A)
