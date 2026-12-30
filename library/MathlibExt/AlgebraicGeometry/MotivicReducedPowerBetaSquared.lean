/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicBocksteinModels
import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesBocksteinEqReducedIntegral
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# The square of the motivic Bockstein

Fix a field $k$, Nisnevich sheafification, finite correspondences with their composition and
additivity laws, a coefficient complex system `B` and a reduced free Nisnevich system `F`.
For any natural number $ℓ$, pointed space $X$ and integers $p,q$, take the coefficient cone
comparison for $ℤ/ℓ → ℤ/ℓ² → ℤ/ℓ$ in weight $q$ to be a quasi-isomorphism, with zero composite
of the coefficient maps. Then the Bockstein sends every class in reduced motivic cohomology
of bidegree $(p,q)$ with coefficients $ℤ/ℓ$ to a class killed by the next Bockstein. This
includes $ℓ = 0$, with `ZMod 0` the integers. No integral cone comparison is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels MotivicBocksteinModels MotivicTorusClassModels
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R₀ : RepresentableSystem D₀ G₀} {S₀ : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀)}
  {N : NisTensorSystem k}
  {B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀) (S := S₀) T N}
  {F : ReducedFreeNisSystem k} {ell : ℕ}

section

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

-- Inserting a unit has a retraction, and the resulting coordinate projections commute.
/-- The morphism of tori given by a map of algebras between their rings of Laurent polynomials. -/
@[expose] public def torusMap (A : StandardSchemes P) {m n : ℕ}
    (f : torusRing k n →ₐ[k] torusRing k m) : A.torus m ⟶ A.torus n :=
  Over.homMk ((A.torusIso m).hom ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    (A.torusIso n).inv) (by
      rw [A.torus_base, A.torus_base, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc, ← Spec.map_comp]
      congr 2
      ext x : 2
      exact f.commutes x)

/-- The composition of `torusMap A f` and `torusMap A g` is `torusMap A (f.comp g)`. -/
public theorem torusMap_comp (A : StandardSchemes P) {m n r : ℕ}
    (f : torusRing k n →ₐ[k] torusRing k m) (g : torusRing k r →ₐ[k] torusRing k n) :
    torusMap A f ≫ torusMap A g = torusMap A (f.comp g) := by
  apply Over.OverMorphism.ext
  change ((A.torusIso m).hom ≫ _ ≫ (A.torusIso n).inv) ≫
    ((A.torusIso n).hom ≫ _ ≫ (A.torusIso r).inv) =
      (A.torusIso m).hom ≫ Spec.map (CommRingCat.ofHom (f.toRingHom.comp g.toRingHom)) ≫ _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp

private def skip (n : ℕ) (i : Fin (n + 1)) : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun v := Fin.insertNth i 0 v
  map_zero' := by ext j; cases j using Fin.succAboveCases i <;> simp
  map_add' v w := by ext j; cases j using Fin.succAboveCases i <;> simp

/-- The projection of the `(n + 1)`-dimensional torus which forgets its `i`-th coordinate. -/
public def projection (A : StandardSchemes P) (n : ℕ) (i : Fin (n + 1)) :
    A.torus (n + 1) ⟶ A.torus n := torusMap A (AddMonoidAlgebra.mapDomainAlgHom k k (skip n i))

/-- The insertion of a unit as `i`-th coordinate is given by the algebra map `insert n i`. -/
public theorem insertion (A : StandardSchemes P) (n : ℕ) (i : Fin (n + 1)) :
    A.unitInsertion n i = torusMap A (A.torusMaps.insert n i) := by
  apply Over.OverMorphism.ext
  change (A.unitInsertion n i).left =
    (A.torusIso n).hom ≫ Spec.map (CommRingCat.ofHom (A.torusMaps.insert n i).toRingHom) ≫ _
  rw [← A.unitInsertion_eq]
  simp

/-- Inserting a unit as `i`-th coordinate, then forgetting this coordinate, is the identity. -/
public theorem insertion_projection (A : StandardSchemes P) (n : ℕ) (i : Fin (n + 1)) :
    A.unitInsertion n i ≫ projection A n i = 𝟙 _ := by
  rw [insertion, projection, torusMap_comp]
  have h : (A.torusMaps.insert n i).comp (AddMonoidAlgebra.mapDomainAlgHom k k (skip n i)) =
      AlgHom.id k _ := by
    apply AddMonoidAlgebra.algHom_ext
    · intro v
      simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, A.torusMaps.monomial_eq, AlgHom.id_apply]
      congr 1
      funext j
      simp [skip]
    · ext
  rw [h]
  apply Over.OverMorphism.ext
  change (A.torusIso n).hom ≫ Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫
    (A.torusIso n).inv = 𝟙 _
  simp

/-- Replacing the `i`-th coordinate of a torus by a unit commutes with doing so for the `j`-th. -/
public theorem projection_comm (A : StandardSchemes P) (n : ℕ) (i j : Fin (n + 1)) :
    (projection A n i ≫ A.unitInsertion n i) ≫ (projection A n j ≫ A.unitInsertion n j) =
      (projection A n j ≫ A.unitInsertion n j) ≫ (projection A n i ≫ A.unitInsertion n i) := by
  simp only [insertion, projection, torusMap_comp]
  congr 1
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    have h (a : Fin (n + 1)) (w : Fin (n + 1) → ℤ) :
        skip n a (fun b => w (a.succAbove b)) = Function.update w a 0 := by
      funext b
      cases b using Fin.succAboveCases a <;> simp [skip, Fin.succAbove_ne]
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, A.torusMaps.monomial_eq, h]
    by_cases hij : i = j
    · rw [hij]
    · rw [Function.update_comm hij]
  · ext

private theorem torsionFree_subobject {V : Type*} [Category* V] [Preadditive V]
    {X Y : V} (i : X ⟶ Y) [Mono i] (a : ℤ) (h : Mono (a • 𝟙 Y)) : Mono (a • 𝟙 X) := by
  apply mono_of_mono_fac (h := i ≫ (a • 𝟙 Y)) (f := i)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id, Category.id_comp]

/-- For a finite family of maps `u i` with `u i ≫ r i = 𝟙` and commuting `r i ≫ u i`, the map to the
cokernel of `u` has a section. -/
public theorem reduced_summand {V : Type*} [Category* V] [Preadditive V]
    {ι : Type} [Finite ι] {X Y : V} [HasCoproduct (fun _ : ι => X)]
    (u : ι → (X ⟶ Y)) (r : ι → (Y ⟶ X)) [HasCokernel (Sigma.desc u)]
    (hu : ∀ i, u i ≫ r i = 𝟙 _) (hc : ∀ i j,
      (r i ≫ u i) ≫ (r j ≫ u j) = (r j ≫ u j) ≫ (r i ≫ u i)) :
    ∃ s : cokernel (Sigma.desc u) ⟶ Y, s ≫ cokernel.π (Sigma.desc u) = 𝟙 _ := by
  classical
  let := Fintype.ofFinite ι
  let π := cokernel.π (Sigma.desc u)
  let e (i : ι) := r i ≫ u i
  have huπ (i : ι) : u i ≫ π = 0 := by
    rw [← Sigma.ι_comp_desc u i, Category.assoc, cokernel.condition, comp_zero]
  have aux (t : Finset ι) : ∃ p : Y ⟶ Y, p ≫ π = π ∧ ∀ j ∈ t, e j ≫ p = 0 := by
    induction t using Finset.induction_on with
    | empty => exact ⟨𝟙 _, Category.id_comp _, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨p, hp, ht⟩ := ih
      refine ⟨p - e i ≫ p, ?_, ?_⟩
      · rw [Preadditive.sub_comp, Category.assoc, hp, show e i = r i ≫ u i from rfl,
          Category.assoc, huπ, comp_zero, sub_zero]
      · intro j hj
        rw [Preadditive.comp_sub, ← Category.assoc]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have he : e j ≫ e j = e j := by
            unfold e
            rw [Category.assoc, ← Category.assoc (u j), hu, Category.id_comp]
          rw [he, sub_self]
        · rw [show e j ≫ e i = e i ≫ e j from hc j i, Category.assoc (e i) (e j), ht j hj,
            comp_zero, sub_self]
  obtain ⟨p, hp, ht⟩ := aux Finset.univ
  have h : Sigma.desc u ≫ p = 0 := by
    apply Sigma.hom_ext
    intro j
    rw [← Category.assoc, Sigma.ι_comp_desc, comp_zero]
    have huj : u j ≫ e j = u j := by rw [show e j = _ from rfl, ← Category.assoc, hu,
      Category.id_comp]
    rw [← huj, Category.assoc, ht j (Finset.mem_univ _), comp_zero]
  refine ⟨cokernel.desc _ p h, (cancel_epi π).mp ?_⟩
  rw [← Category.assoc, cokernel.π_desc, Category.comp_id]
  exact hp

end

local instance moduleLimits : HasLimits (ModuleCat.{1} ℤ) :=
  ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}

-- The unreduced presheaf takes values in free abelian groups of cycles.
omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
private theorem reduced_mono (A : StandardSchemes P) (R : RepresentableSystem D₀ G₀)
    (q : ℕ) (a : ℤ) (ha : a ≠ 0) :
    Mono (a • 𝟙 (reducedTorusPresheaf D₀ G₀ P A R q)) := by
  let L : SmoothScheme k ⥤ TransferPresheaves D₀ G₀ :=
    graphFunctor D₀ G₀ ⋙ R.functor ⋙ (IsAdditiveTransferPresheaf D₀ G₀).ι
  have hL (X : SmoothScheme k) : Mono (a • 𝟙 (L.obj X)) := by
    change Mono (a • 𝟙 (R.functor.obj ⟨X⟩).obj)
    rw [← R.object_eq]
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro U
    rw [NatTrans.app_zsmul, NatTrans.id_app]
    apply torsionFree_subobject (((R.model ⟨X⟩).valueIso U.unop).hom) a
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    change a • x = a • y at h
    exact smul_right_injective (ULift.{1} (Cycles U.unop.scheme X)) ha h
  cases q with
  | zero => exact hL (A.torus 0)
  | succ n =>
    obtain ⟨s, hs⟩ := reduced_summand (fun i => L.map (A.unitInsertion n i))
      (fun i => L.map (projection A n i))
      (fun i => by rw [← Functor.map_comp, insertion_projection, L.map_id])
      (fun i j => by simp only [← Functor.map_comp, projection_comm A n i j])
    have := mono_of_mono_fac hs
    exact torsionFree_subobject s a (hL _)

private theorem torsionFree_map {V W : Type*} [Category* V] [Category* W]
    [Preadditive V] [Preadditive W] (L : V ⥤ W) [L.Additive] [L.PreservesMonomorphisms]
    {X : V} (a : ℤ) (h : Mono (a • 𝟙 X)) : Mono (a • 𝟙 (L.obj X)) := by
  rw [← L.map_id, ← L.map_zsmul]
  exact L.map_mono _

private theorem tate_mono (T : CycleComplexSystem D₀ G₀ P E C A R₀)
    (S : TransferSheafificationModel D₀ G₀) (q n a : ℤ) (ha : a ≠ 0) :
    Mono (a • 𝟙 ((tateComplex D₀ G₀ P E C A R₀ S T q).X n)) := by
  unfold tateComplex
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq]
    let K := (AlgebraicTopology.alternatingFaceMapComplex (NisModules (k := k))).obj
      (singularNis D₀ G₀ P E C A R₀ S T q.toNat)
    let m := n + -(q.toNat : ℤ)
    change Mono (a • 𝟙 ((K.extend negativeEmbedding).X m))
    by_cases h : ∃ i, negativeEmbedding.f i = m
    · obtain ⟨i, hi⟩ := h
      apply torsionFree_subobject (K.extendXIso negativeEmbedding hi).hom
      let d := op (SimplexCategory.mk i)
      let Z := (T.singular q.toNat).object.obj d
      apply torsionFree_subobject (S.underlyingIso.app Z).hom
      apply torsionFree_map (presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ))
      apply torsionFree_map ((Functor.whiskeringLeft _ _ (ModuleCat.{1} ℤ)).obj
        (graphFunctor D₀ G₀).op)
      apply torsionFree_subobject ((T.singular q.toNat).degreeIso d).hom
      apply torsionFree_map ((Functor.whiskeringLeft _ _ (ModuleCat.{1} ℤ)).obj
        (C.tensor.obj ⟨A.simplex.obj d.unop⟩).op)
      exact torsionFree_subobject (T.reduced q.toNat).iso.hom a (reduced_mono A R₀ _ a ha)
    · exact (K.isZero_extend_X negativeEmbedding m (not_exists.mp h)).mono _
  · rw [ite_eq_right hq]
    exact ((HomologicalComplex.eval (NisModules (k := k)) (ComplexShape.up ℤ) n).map_isZero
      (isZero_zero _)).mono _

-- A surjection of constant modules splits on underlying sets. The induced map of
-- constant sheaves is therefore surjective even before passing to local sections.
private theorem constant_epi {V : Type 1} [Category.{0} V] (J : GrothendieckTopology V)
    [HasSheafify J (ModuleCat.{1} ℤ)] (U : Vᵒᵖ) {X Y : ModuleCat.{1} ℤ} (f : X ⟶ Y)
    [Epi f] : Epi (((constantSheaf J (ModuleCat.{1} ℤ)).map f).hom.app U) := by
  let : PreservesColimitsOfSize.{1, 1} (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} ℤ
  let : PreservesFilteredColimits (forget (ModuleCat.{1} ℤ)) :=
    comp_preservesFilteredColimits.{1, 1} (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
      (forget AddCommGrpCat.{1})
  let D := forget (ModuleCat.{1} ℤ)
  have : Epi (D.map f) := (epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective f).mp ‹_›)
  have := isSplitEpi_of_epi (D.map f)
  let L := sheafToPresheaf J (Type 1) ⋙ (evaluation _ (Type 1)).obj U
  let e := Functor.isoWhiskerRight (constantCommuteCompose J (forget (ModuleCat.{1} ℤ))) L
  have : Epi (((D ⋙ constantSheaf J (Type 1)) ⋙ L).map f) := by
    change Epi ((constantSheaf J (Type 1) ⋙ L).map (D.map f))
    infer_instance
  have h := epi_of_epi_fac (e.inv.naturality f).symm
  exact (ModuleCat.epi_iff_surjective _).mpr ((epi_iff_surjective _).mp h)

private theorem constant_exact {V : Type 1} [Category.{0} V] (J : GrothendieckTopology V)
    [HasSheafify J (ModuleCat.{1} ℤ)] (U : Vᵒᵖ) {s : ShortComplex (ModuleCat.{1} ℤ)}
    (hs : s.ShortExact) : ((s.map (constantSheaf J (ModuleCat.{1} ℤ))).map
      (sheafToPresheaf J (ModuleCat.{1} ℤ) ⋙ (evaluation _ _).obj U)).ShortExact := by
  have h : (s.map (constantSheaf J (ModuleCat.{1} ℤ))).ShortExact :=
    hs.map_of_exact (Functor.const _ ⋙ presheafToSheaf J (ModuleCat.{1} ℤ))
  let L := sheafToPresheaf J (ModuleCat.{1} ℤ) ⋙ (evaluation _ _).obj U
  have := h.mono_f
  have := hs.epi_g
  exact { exact := h.exact.map_of_mono_of_preservesKernel L h.mono_f inferInstance
          mono_f := L.map_mono _
          epi_g := constant_epi J U s.g }

-- Transport short exactness without assuming either of the given composites is zero.
private theorem transfer_exact {V : Type*} [Category* V] [HasZeroMorphisms V]
    {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) {s : ShortComplex V} (hs : s.ShortExact)
    (i : X ≅ s.X₁) (j : Y ≅ s.X₂) (l : Z ≅ s.X₃)
    (hf : f ≫ j.hom = i.hom ≫ s.f) (hg : g ≫ l.hom = j.hom ≫ s.g) :
    ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact := by
  have h : f ≫ g = 0 := by
    apply (cancel_mono l.hom).mp
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, s.zero, comp_zero, zero_comp]
  exact ⟨h, ShortComplex.shortExact_of_iso (ShortComplex.isoMk i j l hf.symm hg.symm).symm hs⟩

private theorem exact_sections {ι : Type*} {V : Type*} [Category* ι] [Category* V]
    [Abelian V] {X Y Z : ι ⥤ V} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ U, ∃ hz : f.app U ≫ g.app U = 0, (ShortComplex.mk _ _ hz).ShortExact) :
    ∃ hz : f ≫ g = 0, (ShortComplex.mk _ _ hz).ShortExact := by
  have hz : f ≫ g = 0 := by ext U; exact (h U).choose
  let s := ShortComplex.mk f g hz
  have hh (U : ι) : (s.map ((evaluation ι V).obj U)).ShortExact := (h U).choose_spec
  refine ⟨hz, { mono_f := (NatTrans.mono_iff_mono_app f).mpr fun U => (hh U).mono_f
                epi_g := (NatTrans.epi_iff_epi_app g).mpr fun U => (hh U).epi_g
                exact := ?_ }⟩
  apply (ShortComplex.exact_iff_isZero_homology s).mpr
  apply (Functor.isZero_iff _).mpr
  intro U
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (hh U).exact).of_iso
    (s.mapHomologyIso ((evaluation ι V).obj U)).symm

private theorem tensor_exact (M : ModuleCat.{1} ℤ) [Module.Flat ℤ M]
    {s : ShortComplex (ModuleCat.{1} ℤ)} (hs : s.ShortExact) :
    ∃ h : ModuleCat.ofHom (s.f.hom.lTensor M).toAddMonoidHom.toIntLinearMap ≫
      ModuleCat.ofHom (s.g.hom.lTensor M).toAddMonoidHom.toIntLinearMap = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  have he := lTensor_exact M ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact s).mp
    hs.exact) hs.moduleCat_surjective_g
  have h : ModuleCat.ofHom (s.f.hom.lTensor M).toAddMonoidHom.toIntLinearMap ≫
      ModuleCat.ofHom (s.g.hom.lTensor M).toAddMonoidHom.toIntLinearMap = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact he.apply_apply_eq_zero x
  exact ⟨h, ModuleCat.shortComplex_shortExact _ he
    (Module.Flat.lTensor_preserves_injective_linearMap _ hs.moduleCat_injective_f)
    (LinearMap.lTensor_surjective M hs.moduleCat_surjective_g)⟩

private theorem raw_map (N : NisTensorSystem k) (H : NisModules (k := k))
    {X Y : NisModules (k := k)} (f : X ⟶ Y) (U : (SmoothScheme k)ᵒᵖ) :
    (N.rawMap H H X Y (𝟙 H) f).app U ≫ (N.termIso H Y U).hom =
      (N.termIso H X U).hom ≫ ModuleCat.ofHom ((f.hom.app U).hom.lTensor (H.obj.obj U)) := by
  apply (cancel_epi (N.termIso H X U).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul x y => exact N.rawMap_eq H H X Y (𝟙 H) f U x y

private theorem tensor_constants (N : NisTensorSystem k) (H : NisModules (k := k))
    (hH : ∀ a : ℤ, a ≠ 0 → Mono (a • 𝟙 H)) {s : ShortComplex (ModuleCat.{1} ℤ)}
    (hs : s.ShortExact) :
    ∃ h : (N.functor.obj H).map ((constantSheaf (nisnevichTopology (k := k)) _).map s.f) ≫
        (N.functor.obj H).map ((constantSheaf (nisnevichTopology (k := k)) _).map s.g) = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  let J := nisnevichTopology (k := k)
  let L := constantSheaf J (ModuleCat.{1} ℤ)
  let D := presheafToSheaf J (ModuleCat.{1} ℤ)
  let r {X Y : ModuleCat.{1} ℤ} (f : X ⟶ Y) :=
    N.rawMap H H (L.obj X) (L.obj Y) (𝟙 H) (L.map f)
  have hr {X Y : ModuleCat.{1} ℤ} (f : X ⟶ Y) :
      (N.functor.obj H).map (L.map f) ≫ (N.objectIso H (L.obj Y)).hom =
        (N.objectIso H (L.obj X)).hom ≫ D.map (r f) := by
    simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using
      N.map_eq H H (L.obj X) (L.obj Y) (𝟙 H) (L.map f)
  have hraw (U : (SmoothScheme k)ᵒᵖ) : ∃ h : (r s.f).app U ≫ (r s.g).app U = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
    let ev := sheafToPresheaf J (ModuleCat.{1} ℤ) ⋙ (evaluation _ _).obj U
    have : Module.IsTorsionFree ℤ (H.obj.obj U) := by
      apply Module.isTorsionFree_iff_smul_eq_zero.mpr
      intro a x hx
      refine or_iff_not_imp_left.mpr fun ha => ?_
      have hi := torsionFree_map ev a (hH a ha)
      apply (ModuleCat.mono_iff_injective _).mp hi
      rw [map_zero]
      have h := Int.cast_smul_eq_zsmul ℤ a x
      rw [Int.cast_id] at h
      exact h.symm.trans hx
    obtain ⟨_, ht⟩ := tensor_exact (H.obj.obj U) (constant_exact J U hs)
    exact transfer_exact _ _ ht (N.termIso H (L.obj s.X₁) U) (N.termIso H (L.obj s.X₂) U)
      (N.termIso H (L.obj s.X₃) U) (raw_map N H (L.map s.f) U) (raw_map N H (L.map s.g) U)
  obtain ⟨_, ht⟩ := exact_sections (r s.f) (r s.g) hraw
  exact transfer_exact _ _ (ht.map_of_exact D) (N.objectIso H (L.obj s.X₁))
    (N.objectIso H (L.obj s.X₂)) (N.objectIso H (L.obj s.X₃)) (hr s.f) (hr s.g)

private theorem integral_exact (ell : ℕ) (he : ell ≠ 0) : (integralSequence ell).ShortExact := by
  have h : (ell : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr he
  refine { exact := (ShortComplex.moduleCat_exact_iff _).mpr ?_
           mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
           epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro x hx
    have hz : (x.down : ZMod ell) = 0 := ULift.up_inj.mp hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact ⟨ULift.up y, ULift.ext hy.symm⟩
  · intro x y hxy
    exact ULift.ext (mul_left_cancel₀ h (ULift.up_inj.mp hxy))
  · intro x
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x.down
    exact ⟨ULift.up y, ULift.ext hy⟩

private theorem integralSES (B : CoefficientComplexSystem D₀ G₀ P E C A R₀ S₀ T N)
    (ell : ℕ) (he : ell ≠ 0) (q : ℤ) :
    ∃ h : firstMap B (integralSequence ell) q ≫ secondMap B (integralSequence ell) q = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  let s := integralSequence ell
  have hd (n : ℤ) : ∃ h : (firstMap B s q).f n ≫ (secondMap B s q).f n = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
    obtain ⟨_, ht⟩ := tensor_constants N _ (tate_mono T S₀ q n)
      (integral_exact ell he)
    exact transfer_exact _ _ ht (B.termIso s.X₁ q n) (B.termIso s.X₂ q n) (B.termIso s.X₃ q n)
      (B.coefficient_eq _ _ s.f q n) (B.coefficient_eq _ _ s.g q n)
  have hz : firstMap B s q ≫ secondMap B s q = 0 := by
    ext n : 1
    exact (hd n).choose
  exact ⟨hz, HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => (hd n).choose_spec⟩

attribute [local instance] HasDerivedCategory.standard

-- For modulus zero the second coefficient arrow is the identity.
private theorem boundary_zero {q : ℤ} (M : CoefficientConeSource B (modSequence 0) q) :
    coefficientBoundary B M = 0 := by
  have h : modReduction 0 = 𝟙 (ModCoefficients 0) := by
    ext x
    change (ZMod.castHom (dvd_mul_right 0 0) (ZMod 0)) x.down = x.down
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.down
    rw [← ha, map_intCast]
  let t := ShortComplex.mk _ _ M.zero
  let e := coefficientConeComparison B (modSequence 0) q M.zero
  have : QuasiIso e := M.quasi
  have hi : CochainComplex.mappingCone.inr t.f ≫ e = 𝟙 _ := by
    have hg : t.g = 𝟙 _ := by
      change (B.weightFunctor q).map (modReduction 0) = _
      rw [h, CategoryTheory.Functor.map_id]
      rfl
    exact (CochainComplex.mappingCone.inr_descShortComplex t).trans hg
  have hi' : (asIso (DerivedCategory.Q.map e)).inv =
      DerivedCategory.Q.map (CochainComplex.mappingCone.inr t.f) := by
    apply (cancel_mono (asIso (DerivedCategory.Q.map e)).hom).mp
    rw [Iso.inv_hom_id, asIso_hom, ← Functor.map_comp, hi, CategoryTheory.Functor.map_id]
    rfl
  unfold coefficientBoundary
  rw [hi', ← Category.assoc, ← Functor.map_comp, CochainComplex.mappingCone.inr_triangleδ,
    Functor.map_zero, zero_comp]

private theorem boundary_factor {q : ℤ} (M : CoefficientConeSource B (modSequence ell) q) :
    ∃ d : DerivedCategory.Q.obj ((B.weightFunctor q).obj (ModCoefficients ell)) ⟶
        (DerivedCategory.Q.obj ((B.weightFunctor q).obj integerCoefficients))⟦(1 : ℤ)⟧,
      coefficientBoundary B M = d ≫
        (DerivedCategory.Q.map ((B.weightFunctor q).map (integralReduction ell)))⟦(1 : ℤ)⟧' ∧
      DerivedCategory.Q.map ((B.weightFunctor q).map (integralReduction ell)) ≫ d = 0 := by
  by_cases he : ell = 0
  · subst ell
    exact ⟨0, by rw [boundary_zero, zero_comp], comp_zero⟩
  obtain ⟨hz, hs⟩ := integralSES B ell he q
  let s := ShortComplex.mk _ _ hz
  let t := ShortComplex.mk _ _ M.zero
  let L := B.weightFunctor q
  let m := sequenceComparison ell
  let a : s ⟶ t := {
    τ₁ := L.map m.τ₁
    τ₂ := L.map m.τ₂
    τ₃ := 𝟙 _
    comm₁₂ := by
      change L.map m.τ₁ ≫ L.map (modSequence ell).f = L.map (integralSequence ell).f ≫ L.map m.τ₂
      rw [← L.map_comp, m.comm₁₂, L.map_comp]
    comm₂₃ := by
      have h : L.map m.τ₂ ≫ L.map (modSequence ell).g = L.map (integralSequence ell).g := by
        rw [← L.map_comp, m.comm₂₃, show m.τ₃ = 𝟙 _ from rfl, Category.comp_id]
      rw [Category.comp_id]
      exact h }
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hs
  have : QuasiIso (coefficientConeComparison B (modSequence ell) q M.zero) := M.quasi
  refine ⟨DerivedCategory.triangleOfSESδ hs, ?_,
    Pretriangulated.comp_distTriang_mor_zero₂₃ _ (DerivedCategory.triangleOfSES_distinguished hs)⟩
  have h := coneBoundary_natural s t a
    (asIso (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex s)))
    (asIso (DerivedCategory.Q.map (coefficientConeComparison B (modSequence ell) q M.zero)))
    rfl rfl
  rw [show a.τ₃ = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.id_comp] at h
  simpa only [coefficientBoundary, DerivedCategory.triangleOfSESδ, Category.assoc, asIso_inv,
    a, m, s, t, L, sequenceComparison] using h

/-- The square-zero statement concerns the original coefficient cone boundary. -/
public theorem beta_squared (X : PointedSpaces (k := k)) (p q : ℤ)
    (betaSource : CoefficientConeSource B (modSequence ell) q)
    (u : ReducedCohomology B F X p q (ModCoefficients ell)) :
    bockstein B ell F X (p + 1) q betaSource (bockstein B ell F X p q betaSource u) = 0 := by
  obtain ⟨d, hd, hz⟩ := boundary_factor betaSource
  let r := DerivedCategory.Q.map ((B.weightFunctor q).map (integralReduction ell))
  have hn := (shiftFunctorAdd' _ (1 : ℤ) p (p + 1) (by omega)).inv.naturality r
  dsimp only [Functor.comp_map, r] at hn
  unfold bockstein coefficientConnecting
  rw [hd]
  dsimp only [modSequence]
  simp only [Functor.map_comp, Category.assoc, Iso.app_inv]
  rw [← Category.assoc _ ((shiftFunctorAdd' _ (1 : ℤ) p (p + 1) (by omega)).inv.app _),
    hn, Category.assoc, ← Category.assoc _ (d⟦p + 1⟧'), ← Functor.map_comp, hz, Functor.map_zero]
  simp

end WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted
