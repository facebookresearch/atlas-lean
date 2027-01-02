/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
import MathlibExt.AlgebraicTopology.SimplicialObject.WeakEquivalenceHomology
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.AlgebraicTopology.DoldKan.QuasiIso
import MathlibExt.AlgebraicTopology.ModuleMooreComplex
import Mathlib.Algebra.Category.ModuleCat.Colimits
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Homotopy
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import MathlibExt.Algebra.Category.CommAlgCat.Free
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Cofibrant replacement of simplicial commutative algebras

Apply the small object argument to the initial map, using the free polynomial algebra on each
simplicial boundary inclusion. On underlying simplicial sets, the right factor lifts against every
monomorphism; a section and a cylinder lift make its realization a homotopy equivalence.

Conversely, for a Kan fibration that is a realization weak equivalence, the normalized module map
is a quasi-isomorphism. Lift a horn first. The discrepancy on the missing face is a cycle in the
kernel, and a Moore chain bounding it corrects the lift without changing the other faces.

## References

* [Toën and Vezzosi, Homotopical Algebraic Geometry II][toenVezzosiHAGII]
-/

public noncomputable section

open CategoryTheory Limits Opposite SSet AlgebraicTopology
open MonoidalCategory CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.Replacement

variable {k : Type u} [CommRing k] {A B : SAlg k} (p : A ⟶ B)

private abbrev modObj (A : SAlg k) := A ⋙ toModules k
private abbrev modMap := Functor.whiskerRight p (toModules k)
private abbrev N (A : SAlg k) := (normalizedMooreComplex _).obj (modObj A)
private abbrev Nmap := (normalizedMooreComplex _).map (modMap p)

private lemma trivial_quasiIso (hp : IsAlgebraTrivialFibration p) : QuasiIso (Nmap p) := by
  let F := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let q := modMap p
  apply SimplicialObject.quasiIso_normalizedMap_of_alternatingMap
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).mp
  change QuasiIso ((alternatingFaceMapComplex _ ⋙ F.mapHomologicalComplex _).map q)
  rw [map_alternatingFaceMapComplex]
  exact SimplicialAbelianGroup.quasiIso_alternatingFaceMapComplex_map (Functor.whiskerRight q F)
    hp.1 hp.2

private abbrev coord (A : SAlg k) (n : ℕ) := ModuleMooreComplex.termEquiv (modObj A) n

private def raw {n : ℕ} (x : (N A).X n) : A _⦋n⦌ := (coord A n x).val

private lemma raw_inj {n : ℕ} : Function.Injective (raw (A := A) (n := n)) :=
  Subtype.val_injective.comp (coord A n).injective

private lemma raw_d {n : ℕ} (x : (N A).X (n + 1)) :
    raw ((N A).d (n + 1) n x) = (A.δ 0).hom (raw x) :=
  ModuleMooreComplex.termEquiv_d_value (modObj A) n x

private lemma raw_map {n : ℕ} (x : (N A).X n) :
    raw ((Nmap p).f n x) = (p.app _).hom (raw x) :=
  ModuleMooreComplex.termEquiv_map_value (modObj A) (modMap p) n x

private lemma raw_faces {n : ℕ} (x : (N A).X (n + 1)) (j : Fin (n + 1)) :
    (A.δ j.succ).hom (raw x) = 0 :=
  (ModuleMooreComplex.mem_normalizedSubmodule (modObj A) n _).mp (coord A _ x).property j

private def pack {n : ℕ} (x : A _⦋n + 1⦌) (hx : ∀ j : Fin (n + 1), (A.δ j.succ).hom x = 0) :
    (N A).X (n + 1) :=
  (coord A _).symm ⟨x, (ModuleMooreComplex.mem_normalizedSubmodule (modObj A) n x).mpr hx⟩

private lemma raw_pack {n : ℕ} (x : A _⦋n + 1⦌) (hx : ∀ j : Fin (n + 1), (A.δ j.succ).hom x = 0) :
    raw (pack x hx) = x := congrArg Subtype.val ((coord A _).apply_symm_apply _)

private abbrev U (A : SAlg k) := (underlying k).obj A

private abbrev valSimplex {n : ℕ} (b : Δ[n] ⟶ U A) : A _⦋n⦌ := yonedaEquiv b

private lemma val_face {n : ℕ} (b : Δ[n + 1] ⟶ U A) (i : Fin (n + 2)) :
    (A.δ i).hom (valSimplex b) = valSimplex (stdSimplex.δ i ≫ b) :=
  yonedaEquiv_naturality _ b

private def zeroMap (T : SSet.{u}) (A : SAlg k) : T ⟶ U A where
  app n := ↾fun _ => (0 : A.obj n)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun _ => (map_zero (A.map g).hom).symm

-- Lift a normalized simplex by prescribing zero on its zeroth horn.
private lemma surjPos (hp : IsAlgebraFibration p) (n : ℕ) :
    Function.Surjective ((Nmap p).f (n + 1)) := by
  intro y
  let b : Δ[n + 1] ⟶ U B := yonedaEquiv.symm (raw y)
  let a := zeroMap (Λ[n + 1, 0] : SSet.{u}) A
  have lifts := hp _ (modelCategoryQuillen.horn_ι_mem_J (n + 1) 0)
  let sq : CommSq a (horn (n + 1) 0).ι ((underlying k).map p) b := by
    constructor
    apply horn.hom_ext'
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    apply yonedaEquiv.injective
    rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
    change (p.app _).hom 0 = (B.δ i.succ).hom (valSimplex b)
    rw [map_zero, show valSimplex b = raw y from SSet.yonedaEquiv.apply_symm_apply _]
    exact (raw_faces y i).symm
  let x := valSimplex sq.lift
  have faces (j : Fin (n + 1)) : (A.δ j.succ).hom x = 0 := by
    change (A.δ j.succ).hom (valSimplex sq.lift) = 0
    rw [val_face, ← horn.ι_ι 0 j.succ (Fin.succ_ne_zero j), Category.assoc, sq.fac_left]
    rfl
  refine ⟨pack x faces, raw_inj ?_⟩
  rw [raw_map, raw_pack]
  exact (yonedaEquiv_comp sq.lift ((underlying k).map p)).symm.trans
    ((congrArg SSet.yonedaEquiv sq.fac_right).trans (SSet.yonedaEquiv.apply_symm_apply _))

private lemma raw_zero {n : ℕ} : raw (0 : (N A).X n) = 0 :=
  congrArg Subtype.val ((coord A n).map_zero)

-- Surjectivity in positive degrees lets us choose the bounding chain inside the kernel.
private lemma boundsInKernel (hp : IsAlgebraTrivialFibration p) {n : ℕ} (z : (N A).X n)
    (hz : (N A).d n ((ComplexShape.down ℕ).next n) z = 0) (hzp : (Nmap p).f n z = 0) :
    ∃ t : (N A).X (n + 1), (N A).d (n + 1) n t = z ∧ (Nmap p).f (n + 1) t = 0 := by
  have hq := trivial_quasiIso p hp
  have crit (i : ℕ) := (HomologicalComplex.moduleCat_quasiIsoAt_iff (Nmap p) (i + 1) i _
    (by simp) rfl).mp (hq.quasiIsoAt i)
  obtain ⟨a, ha⟩ := (crit n).1 z hz 0 (by rw [map_zero, hzp])
  have hcycle : (N B).d (n + 1) n ((Nmap p).f (n + 1) a) = 0 := by
    change (((Nmap p).f (n + 1) ≫ (N B).d (n + 1) n) a) = 0
    rw [(Nmap p).comm, ConcreteCategory.comp_apply, ha, hzp]
  have nextCrit := (crit (n + 1)).2
  rw [ChainComplex.next_nat_succ] at nextCrit
  obtain ⟨b, c, hb, hc⟩ := nextCrit _ hcycle
  obtain ⟨c', hc'⟩ := surjPos p hp.1 (n + 1) c
  refine ⟨a - (b + (N A).d (n + 2) (n + 1) c'), ?_, ?_⟩
  · have d2 : (N A).d (n + 1) n ((N A).d (n + 2) (n + 1) c') = 0 :=
      ConcreteCategory.congr_hom ((N A).d_comp_d (n + 2) (n + 1) n) c'
    change (N A).d (n + 1) n b = 0 at hb
    rw [map_sub, map_add, hb, d2, add_zero, sub_zero, ha]
  · have comm := ConcreteCategory.congr_hom ((Nmap p).comm (n + 2) (n + 1)) c'
    change (N B).d (n + 2) (n + 1) ((Nmap p).f (n + 2) c') =
      (Nmap p).f (n + 1) ((N A).d (n + 2) (n + 1) c') at comm
    rw [map_sub, map_add, ← comm, hc', hc, sub_self]

private lemma surjZero (hp : IsAlgebraTrivialFibration p) : Function.Surjective ((Nmap p).f 0) := by
  intro y
  have hq := trivial_quasiIso p hp
  have crit := (HomologicalComplex.moduleCat_quasiIsoAt_iff (Nmap p) 1 0 _ (by simp) rfl).mp
    (hq.quasiIsoAt 0)
  obtain ⟨a, c, _, hac⟩ := crit.2 y (by simp)
  obtain ⟨b, hb⟩ := surjPos p hp.1 0 c
  refine ⟨a + (N A).d 1 0 b, ?_⟩
  have comm : (N B).d 1 0 ((Nmap p).f 1 b) = (Nmap p).f 0 ((N A).d 1 0 b) :=
    ConcreteCategory.congr_hom ((Nmap p).comm 1 0) b
  rw [map_add, ← comm, hb, hac]

private abbrev facet {n : ℕ} (a : (∂Δ[n + 1] : SSet) ⟶ U A) (i : Fin (n + 2)) :=
  valSimplex (boundary.ι i ≫ a)

private lemma facet_relation {n : ℕ} (a : (∂Δ[n + 2] : SSet) ⟶ U A) (j : Fin (n + 2)) :
    (A.δ j).hom (facet a 0) = (A.δ 0).hom (facet a j.succ) := by
  rw [facet, facet, val_face, val_face]
  apply congrArg valSimplex
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (boundary (n + 2)).ι).mp
  simp only [Category.assoc, boundary.ι_ι]
  exact (stdSimplex.δ_comp_δ (Fin.zero_le j)).symm

private def hornIncl (n : ℕ) : (Λ[n + 1, 0] : SSet.{u}) ⟶ ∂Δ[n + 1] :=
  Subcomplex.homOfLE (by
    rw [horn_eq_iSup]
    exact iSup_le fun j => face_singleton_compl_le_boundary j.val)

private lemma restriction (n : ℕ) (i : Fin (n + 1)) :
    horn.ι 0 i.succ (Fin.succ_ne_zero i) ≫ hornIncl.{u} n = boundary.ι i.succ := by
  apply (cancel_mono (boundary (n + 1)).ι).mp
  rw [Category.assoc, boundary.ι_ι]
  exact horn.ι_ι 0 i.succ (Fin.succ_ne_zero i)

private def packZero (x : A _⦋0⦌) : (N A).X 0 := (coord A 0).symm ⟨x, Submodule.mem_top⟩

private lemma raw_packZero (x : A _⦋0⦌) : raw (packZero x) = x :=
  congrArg Subtype.val ((coord A 0).apply_symm_apply _)

-- Turn an element with all faces zero into a Moore cycle, including in degree zero.
private lemma cycleOfFaces {n : ℕ} (x : A _⦋n⦌)
    (hx : ∀ (m : ℕ) (e : n = m + 1), ∀ j : Fin (m + 2),
      (A.δ j).hom (e ▸ x) = 0) :
    ∃ z : (N A).X n, raw z = x ∧ (N A).d n ((ComplexShape.down ℕ).next n) z = 0 := by
  cases n with
  | zero => exact ⟨packZero x, raw_packZero x, by simp⟩
  | succ n =>
    let z := pack x (fun j => hx n rfl j.succ)
    have ez : raw z = x := raw_pack ..
    rw [ChainComplex.next_nat_succ]
    refine ⟨z, ez, raw_inj ?_⟩
    rw [raw_d, ez, raw_zero, hx n rfl 0]

private lemma val_map {n : ℕ} (f : Δ[n] ⟶ U A) :
    (p.app _).hom (valSimplex f) = valSimplex (f ≫ (underlying k).map p) := rfl

private lemma correctBoundary (hp : IsAlgebraTrivialFibration p) {n : ℕ}
    (a : (∂Δ[n + 1] : SSet) ⟶ U A) (b : Δ[n + 1] ⟶ U B)
    (sq : CommSq a (boundary (n + 1)).ι ((underlying k).map p) b) : sq.HasLift := by
  let h := hornIncl n
  let sh : CommSq (h ≫ a) (horn (n + 1) 0).ι ((underlying k).map p) b :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc]; rfl⟩
  have hornLift := hp.1 _ (modelCategoryQuillen.horn_ι_mem_J (n + 1) 0)
  let x := valSimplex sh.lift
  have pos (i : Fin (n + 1)) : (A.δ i.succ).hom x = facet a i.succ := by
    change (A.δ i.succ).hom (valSimplex sh.lift) = _
    rw [val_face, ← horn.ι_ι 0 i.succ (Fin.succ_ne_zero i), Category.assoc, sh.fac_left]
    change valSimplex (horn.ι 0 i.succ _ ≫ hornIncl n ≫ a) = _
    rw [← Category.assoc, restriction]
  have px : (p.app _).hom x = valSimplex b :=
    (val_map p sh.lift).trans (congrArg valSimplex sh.fac_right)
  let err := facet a 0 - (A.δ 0).hom x
  have ep : (p.app _).hom err = 0 := by
    have en := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ 0).op) x
    change (p.app _).hom ((A.δ 0).hom x) = (B.δ 0).hom ((p.app _).hom x) at en
    rw [show err = facet a 0 - (A.δ 0).hom x from rfl, map_sub, en, px, val_face]
    apply sub_eq_zero.mpr
    exact (val_map p _).trans (congrArg valSimplex (by
      rw [Category.assoc, sq.w, boundary.ι_ι_assoc]))
  obtain ⟨z, ez, hz⟩ := cycleOfFaces err (by
    rintro m rfl j
    change (A.δ j).hom (facet a 0 - (A.δ 0).hom x) = 0
    rw [map_sub, facet_relation, ← pos j, sub_eq_zero]
    exact ConcreteCategory.congr_hom (A.δ_comp_δ (Fin.zero_le j)) x)
  obtain ⟨t, ht, ht'⟩ := boundsInKernel p hp z hz (raw_inj (by rw [raw_map, ez, ep, raw_zero]))
  let l : Δ[n + 1] ⟶ U A := SSet.yonedaEquiv.symm (x + raw t)
  have el : valSimplex l = x + raw t := SSet.yonedaEquiv.apply_symm_apply _
  refine ⟨⟨⟨l, boundary.hom_ext fun i => ?_, ?_⟩⟩⟩
  · apply SSet.yonedaEquiv.injective
    rw [boundary.ι_ι_assoc]
    change valSimplex (stdSimplex.δ i ≫ l) = facet a i
    rw [← val_face, el, map_add]
    refine Fin.cases ?_ (fun j => ?_) i
    · have et := (raw_d t).symm.trans ((congrArg raw ht).trans ez)
      change (A.δ 0).hom x + (A.δ 0).hom (raw t) = facet a 0
      rw [et]
      exact add_sub_cancel ..
    · rw [raw_faces, add_zero, pos]
  · apply SSet.yonedaEquiv.injective
    change valSimplex (l ≫ (underlying k).map p) = valSimplex b
    rw [← val_map, el, map_add, px, ← raw_map, ht', raw_zero, add_zero]

private lemma boundaryOfTrivial (hp : IsAlgebraTrivialFibration p) :
    modelCategoryQuillen.I.rlp ((underlying k).map p) := by
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := surjZero p hp (packZero (valSimplex b))
    let l : Δ[0] ⟶ U A := SSet.yonedaEquiv.symm (raw x)
    refine ⟨⟨⟨l, boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    change valSimplex (l ≫ (underlying k).map p) = valSimplex b
    rw [← val_map, show valSimplex l = raw x from SSet.yonedaEquiv.apply_symm_apply _,
      ← raw_map, hx, raw_packZero]
  | succ n => exact correctBoundary p hp a b sq

section Cylinder

private def ends (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n × Bool
  map f := ↾fun v => (X.map f v.1, v.2)
  map_id n := by rw [X.map_id]; rfl
  map_comp f g := by rw [X.map_comp]; rfl

private def endsMap {X Y : SSet.{u}} (a b : X ⟶ Y) : ends X ⟶ Y where
  app n := ↾fun v => if v.2 then b.app n v.1 else a.app n v.1
  naturality n m f := by
    ext ⟨x, t⟩
    cases t
    · exact NatTrans.naturality_apply a f x
    · exact NatTrans.naturality_apply b f x

private def endInclusion (X : SSet.{u}) := endsMap (X := X) ι₀ ι₁
private instance monoEndInclusion (X : SSet.{u}) : Mono (endInclusion X) := by
  apply +allowSynthFailures NatTrans.mono_of_mono_app
  intro n
  rw [mono_iff_injective]
  intro ⟨x, t⟩ ⟨y, s⟩ h
  let first (z : (X ⊗ Δ[1]).obj n) : X.obj n := z.1
  let vertex (z : (X ⊗ Δ[1]).obj n) : Fin 2 := (stdSimplex.objEquiv z.2).toOrderHom 0
  cases t <;> cases s
  · exact Prod.ext (congrArg first h) rfl
  · exact False.elim (Fin.zero_ne_one (n := 0) (congrArg vertex h))
  · exact False.elim (Fin.zero_ne_one (n := 0) (congrArg vertex h).symm)
  · exact Prod.ext (congrArg first h) rfl

private lemma weakOfBoundary {X Y : SSet.{u}} (p : X ⟶ Y) (hp : modelCategoryQuillen.I.rlp p) :
    WeakEquivalence p := by
  rw [← SSet.rlp_monomorphisms] at hp
  let empty := (⊥ : Y.Subcomplex)
  have initialLift := hp empty.ι (MorphismProperty.monomorphisms.infer_property _)
  let base : CommSq (Subcomplex.isInitialBot.to X) empty.ι p (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := base.lift
  have section_eq : s ≫ p = 𝟙 Y := base.fac_right
  have endLift := hp (endInclusion X) (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (endsMap (p ≫ s) (𝟙 X)) (endInclusion X) p (fst X Δ[1] ≫ p) := by
    constructor
    ext n ⟨x, t⟩
    cases t
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (by simp [section_eq] :
        (p ≫ s) ≫ p = p) n) x
    · rfl
  let H : SSet.Homotopy (p ≫ s) (𝟙 X) := {
    h := sq.lift
    h₀ := by
      change ι₀ ≫ sq.lift = p ≫ s
      ext n x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n)
        (⟨x, false⟩ : (ends X).obj n)
    h₁ := by
      change ι₁ ≫ sq.lift = 𝟙 X
      ext n x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n)
        (⟨x, true⟩ : (ends X).obj n)
    rel := by ext n x; exact False.elim x.1.property }
  have leftH := H.homotopic_toTop
  rw [SSet.toTop.map_comp, SSet.toTop.map_id] at leftH
  apply IsWeakHomotopyEquivalence.ofEquiv (X := SSet.toTop.obj X) (Y := SSet.toTop.obj Y)
    ⟨(SSet.toTop.map p).hom, (SSet.toTop.map s).hom, leftH, ?_⟩
  change (SSet.toTop.map s ≫ SSet.toTop.map p).hom.Homotopic _
  rw [← SSet.toTop.map_comp, section_eq, SSet.toTop.map_id]
  exact .refl _

end Cylinder

variable (k : Type u) [CommRing k]
private abbrev polynomial : SSet.{u} ⥤ SAlg k :=
  (Functor.whiskeringRight _ _ _).obj (CommAlgCat.free.{u, u} k)
private def polynomialAdj : polynomial k ⊣ underlying k :=
  (CommAlgCat.freeForgetAdjunction.{u, u} k).whiskerRight _
private abbrev generators : MorphismProperty (SAlg k) :=
  .ofHoms fun n : ℕ => (polynomial k).map (boundary n).ι
variable {k} in
private lemma generators_iff {A B : SAlg k} {p : A ⟶ B} :
    (generators k).rlp p ↔ modelCategoryQuillen.I.rlp ((underlying k).map p) := by
  constructor
  · rintro h _ _ _ ⟨n⟩
    exact ((polynomialAdj k).hasLiftingProperty_iff _ _).mp (h _ ⟨n⟩)
  · rintro h _ _ _ ⟨n⟩
    exact ((polynomialAdj k).hasLiftingProperty_iff _ _).mpr (h _ ⟨n⟩)

private instance accessibleUnderlying : (underlying k).IsFinitelyAccessible.{u} := by
  rw [Functor.isFinitelyAccessible_iff_preservesFilteredColimits]
  constructor
  intro J instJ filteredJ
  have ringColimits : PreservesColimitsOfShape J (forget CommRingCat.{u}) := inferInstance
  have connected : IsConnected J := IsFiltered.isConnected J
  have underColimits : PreservesColimitsOfShape J (Under.forget (CommRingCat.of k)) := inferInstance
  have algColimits : PreservesColimitsOfShape J (forget (CommAlgCat.{u} k)) :=
    inferInstanceAs (PreservesColimitsOfShape J ((commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat.{u}))
  unfold underlying
  infer_instance

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private instance eligible :
    (generators k).IsCardinalForSmallObjectArgument Cardinal.aleph0.{u} where
  isSmall := MorphismProperty.isSmall_ofHoms _
  preservesColimit i hi f hf := by
    obtain ⟨n⟩ := hi
    have finiteDomain : IsFinitelyPresentable.{u} ((polynomial k).obj (boundary n)) :=
      (polynomialAdj k).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} (boundary n)
    infer_instance

private def initialArrows (C : Type*) [Category* C] [HasInitial C] : C ⥤ Arrow C where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)

private abbrev factData :=
  SmallObject.functorialFactorizationData (generators k) Cardinal.aleph0.{u}

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.Replacement

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.Replacement

/-- Choose the standard actual algebra replacement with augmentation. -/
noncomputable def simplicial_algebra_replacement_functor (k : Type u) [CommRing k] :
    AlgebraReplacementFunctor k where
  functor := initialArrows (SAlg k) ⋙ (factData k).Z
  augmentation := {
    app A := (factData k).p.app (Arrow.mk (initial.to A))
    naturality _ _ f := (factData k).p.naturality ((initialArrows (SAlg k)).map f) }
  cofibrant A B C p hp f := by
    have isRight := (generators_iff (p := p)).mpr (boundaryOfTrivial p hp)
    have lift := (factData k).hi (Arrow.mk (initial.to A)) p isRight
    let sq : CommSq (initial.to B) ((factData k).i.app (Arrow.mk (initial.to A))) p f :=
      ⟨initial.hom_ext _ _⟩
    obtain ⟨⟨g, _, hg⟩⟩ := (lift.sq_hasLift sq).exists_lift
    exact ⟨g, hg⟩
  trivialFibration A := by
    let p := (factData k).p.app (Arrow.mk (initial.to A))
    have hb := (generators_iff (p := p)).mp ((factData k).hp _)
    refine ⟨?_, weakOfBoundary _ hb⟩
    rw [← SSet.rlp_monomorphisms] at hb
    exact MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ hb
