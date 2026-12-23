/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesIntegralCoefficientSequenceExact
public import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesModCoefficientSequenceExact
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Mapping cones of the motivic coefficient sequences

For each prime ℓ and weight, the integral and mod-ℓ coefficient sequences give
quasi-isomorphisms from the respective mapping cones to the mod-ℓ complex.

Source: Voevodsky, arXiv:math/0107109v1, Construction 5.3 and Sections 6/9.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicBocksteinModels NisnevichTransferModels EffectiveMotivicComplexModels
open scoped ZeroObject Simplicial

section Torus
variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)
  {n m r : ℕ}

private def torusHom (a : torusRing k n →ₐ[k] torusRing k m) : A.torus m ⟶ A.torus n :=
  Over.homMk ((A.torusIso m).hom ≫ Spec.map (CommRingCat.ofHom a.toRingHom) ≫
    (A.torusIso n).inv) (by
      rw [A.torus_base, A.torus_base m]
      have h : CommRingCat.ofHom (algebraMap k (torusRing k n)) ≫
          CommRingCat.ofHom a.toRingHom = CommRingCat.ofHom (algebraMap k (torusRing k m)) := by
        ext x : 2
        exact a.commutes x
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, h])

private theorem torusHom_comp (a : torusRing k n →ₐ[k] torusRing k m)
    (b : torusRing k r →ₐ[k] torusRing k n) :
    torusHom A a ≫ torusHom A b = torusHom A (a.comp b) := by
  apply Over.OverMorphism.ext
  change ((A.torusIso m).hom ≫ Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (A.torusIso n).inv) ≫
    ((A.torusIso n).hom ≫ Spec.map (CommRingCat.ofHom b.toRingHom) ≫ (A.torusIso r).inv) = _
  have h : CommRingCat.ofHom (a.comp b).toRingHom =
      CommRingCat.ofHom b.toRingHom ≫ CommRingCat.ofHom a.toRingHom := rfl
  simp only [torusHom, Over.homMk_left, Category.assoc, Iso.inv_hom_id_assoc, h, Spec.map_comp]

private theorem unitInsertion_eq_torusHom (i : Fin (n + 1)) :
    A.unitInsertion n i = torusHom A (A.torusMaps.insert n i) := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (A.torusIso n).inv, ← cancel_mono (A.torusIso (n + 1)).hom,
    Category.assoc, A.unitInsertion_eq]
  simp [torusHom]

private def insertZero (i : Fin (n + 1)) : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun v := Fin.insertNth (α := fun _ => ℤ) i 0 v
  map_zero' := by
    funext j
    cases j using Fin.succAboveCases i <;> simp
  map_add' v w := by simpa using Fin.insertNth_add (α := fun _ => ℤ) i 0 0 v w

private def projRing (k : Type) [Field k] (i : Fin (n + 1)) :
    torusRing k n →ₐ[k] torusRing k (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom k k (insertZero i)

private theorem projRing_single (i : Fin (n + 1)) (v : Fin n → ℤ) (a : k) :
    projRing k i (AddMonoidAlgebra.single v a) =
      AddMonoidAlgebra.single (Fin.insertNth (α := fun _ => ℤ) i 0 v) a :=
  AddMonoidAlgebra.mapDomain_single (f := insertZero i)

private theorem projRing_insert (i : Fin (n + 1)) (v : Fin (n + 1) → ℤ) (a : k) :
    ((projRing k i).comp (A.torusMaps.insert n i)) (AddMonoidAlgebra.single v a) =
      AddMonoidAlgebra.single (Function.update v i 0) a := by
  rw [AlgHom.comp_apply, A.torusMaps.monomial_eq, projRing_single]
  exact congrArg (fun w => AddMonoidAlgebra.single w a) (Fin.insertNth_removeNth i 0 v)

private theorem unitInsertion_proj (i : Fin (n + 1)) :
    A.unitInsertion n i ≫ torusHom A (projRing k i) = 𝟙 _ := by
  have h : (A.torusMaps.insert n i).comp (projRing k i) = AlgHom.id k _ := by
    apply AlgHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single v a => simp only [AlgHom.comp_apply, projRing_single, A.torusMaps.monomial_eq,
        Fin.insertNth_apply_succAbove, AlgHom.id_apply]
  rw [unitInsertion_eq_torusHom, torusHom_comp, h]
  apply Over.OverMorphism.ext
  change (A.torusIso n).hom ≫ Spec.map (𝟙 _) ≫ (A.torusIso n).inv = 𝟙 _
  simp

private theorem torusReset_comm (i j : Fin (n + 1)) :
    (torusHom A (projRing k i) ≫ A.unitInsertion n i) ≫
        (torusHom A (projRing k j) ≫ A.unitInsertion n j) =
      (torusHom A (projRing k j) ≫ A.unitInsertion n j) ≫
        (torusHom A (projRing k i) ≫ A.unitInsertion n i) := by
  by_cases hij : i = j
  · subst i; rfl
  simp only [unitInsertion_eq_torusHom, torusHom_comp]
  apply congrArg (torusHom A)
  apply AlgHom.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single v a => rw [AlgHom.comp_apply, projRing_insert, projRing_insert,
      AlgHom.comp_apply, projRing_insert, projRing_insert, Function.update_comm hij]
end Torus

private theorem cokernelRetract {V : Type*} [Category* V] [Abelian V]
    {X Y : V} {ι : Type} [Finite ι] [HasCoproduct (fun _ : ι => X)]
    (u : ι → (X ⟶ Y)) (r : ι → (Y ⟶ X)) (hu : ∀ i, u i ≫ r i = 𝟙 X)
    (hc : ∀ i j, (r i ≫ u i) ≫ (r j ≫ u j) = (r j ≫ u j) ≫ (r i ≫ u i)) :
    Nonempty (Retract (cokernel (Sigma.desc u)) Y) := by
  classical
  let := Fintype.ofFinite ι
  let π := cokernel.π (Sigma.desc u)
  let p (i : ι) := r i ≫ u i
  have hp (i : ι) : p i ≫ π = 0 := by
    have h : u i ≫ π = 0 := by
      rw [← Sigma.ι_comp_desc_assoc u i π, show Sigma.desc u ≫ π = 0 from cokernel.condition _,
        comp_zero]
    unfold p
    rw [Category.assoc, h, comp_zero]
  have aux (s : Finset ι) : ∃ a : Y ⟶ Y, a ≫ π = π ∧
      (∀ i ∈ s, u i ≫ a = 0) ∧ ∀ j, p j ≫ a = a ≫ p j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨𝟙 _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a, ha, hz, hcomm⟩ := ih
      refine ⟨a - a ≫ p i, ?_, ?_, ?_⟩
      · rw [Preadditive.sub_comp, Category.assoc, hp, comp_zero, sub_zero, ha]
      · intro j hj
        rw [Preadditive.comp_sub]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [← hcomm, ← Category.assoc, show u j ≫ p j = u j by
            simp [p, ← Category.assoc, hu], sub_self]
        · rw [← Category.assoc, hz j hj, zero_comp, sub_zero]
      · intro j
        rw [Preadditive.comp_sub, Preadditive.sub_comp, ← Category.assoc, hcomm,
          Category.assoc a (p j) (p i), Category.assoc a (p i) (p j),
          show p j ≫ p i = p i ≫ p j from hc j i]
  obtain ⟨a, ha, hz, _⟩ := aux Finset.univ
  have h : Sigma.desc u ≫ a = 0 := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, hz i (Finset.mem_univ _), comp_zero]
  refine ⟨⟨cokernel.desc _ a h, π, ?_⟩⟩
  apply (cancel_epi π).mp
  rw [← Category.assoc, cokernel.π_desc, ha, Category.comp_id]

private def RegularZ {V : Type*} [Category* V] [Preadditive V] (X : V) :=
  ∀ z : ℤ, IsRegular z → Mono (z • 𝟙 X)

private theorem RegularZ.of_mono {V : Type*} [Category* V] [Preadditive V]
    {X Y : V} (i : X ⟶ Y) [Mono i] (h : RegularZ Y) : RegularZ X := by
  intro z hz
  have := h z hz
  have : Mono ((z • 𝟙 X) ≫ i) := by
    rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id i,
      ← Preadditive.comp_zsmul]
    infer_instance
  exact mono_of_mono _ i

private theorem RegularZ.map {V W : Type*} [Category* V] [Category* W]
    [Preadditive V] [Preadditive W] {X : V} (h : RegularZ X)
    (F : V ⥤ W) [F.Additive] [F.PreservesMonomorphisms] : RegularZ (F.obj X) := by
  intro z hz
  have := h z hz
  simpa only [F.map_zsmul, F.map_id] using F.map_mono (z • 𝟙 X)

private theorem regularZ_functor {V : Type*} [Category* V] (F : V ⥤ ModuleCat.{1} ℤ)
    (h : ∀ X, RegularZ (F.obj X)) : RegularZ F := by
  intro z hz
  have (X : V) : Mono ((z • 𝟙 F).app X) := by
    let L := (evaluation V (ModuleCat.{1} ℤ)).obj X
    change Mono (L.map (z • 𝟙 F))
    rw [L.map_zsmul, L.map_id]
    exact h X z hz
  exact NatTrans.mono_of_mono_app _

private theorem regularZ_module (X : ModuleCat.{1} ℤ) :
    RegularZ X ↔ Module.IsTorsionFree ℤ X := by
  have he (z : ℤ) : Mono (z • 𝟙 X) ↔ IsSMulRegular X z := by
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (z • 𝟙 X).hom ↔ _
    rw [ModuleCat.hom_zsmul, ModuleCat.hom_id]
    rfl
  change RegularZ X ↔ @Module.IsTorsionFree ℤ X _ _ (inferInstance : Module ℤ X)
  have eq : (inferInstance : Module ℤ X) = AddCommGroup.toIntModule X := Subsingleton.elim _ _
  rw [eq]
  let _ := AddCommGroup.toIntModule X
  exact ⟨fun h => ⟨fun z hz => (he z).mp (h z hz)⟩,
    fun h z hz => (he z).mpr (h.isSMulRegular hz)⟩

section Tate

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G}

private theorem regularZ_representable (R : RepresentableSystem D G)
    (X : CorrespondenceObject D G) : RegularZ (R.functor.obj X).obj := by
  rw [← R.object_eq X]
  apply regularZ_functor
  intro U
  apply RegularZ.of_mono ((R.model X).valueIso U.unop).hom
  rw [regularZ_module]
  change Module.IsTorsionFree ℤ (ULift.{1} (Cycles U.unop.scheme X.scheme))
  infer_instance

private theorem regularZ_reduced (A : StandardSchemes P) (R : RepresentableSystem D G)
    (q : ℕ) : RegularZ (reducedTorusPresheaf D G P A R q) := by
  cases q with
  | zero => exact regularZ_representable R ⟨A.torus 0⟩
  | succ n =>
    let F := graphFunctor D G ⋙ R.functor ⋙ (IsAdditiveTransferPresheaf D G).ι
    obtain ⟨e⟩ := cokernelRetract (fun i => F.map (A.unitInsertion n i))
      (fun i => F.map (torusHom A (projRing k i)))
      (fun i => by rw [← F.map_comp, unitInsertion_proj, F.map_id])
      (fun i j => by simp only [← F.map_comp, torusReset_comm A i j])
    have : Mono (e.i ≫ e.r) := by rw [e.retract]; infer_instance
    have hm : Mono e.i := mono_of_mono e.i e.r
    exact @RegularZ.of_mono _ _ _ _ _ e.i hm (regularZ_representable R ⟨A.torus (n + 1)⟩)

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R)}

private theorem regularZ_singular (q : ℕ) (j : SimplexCategoryᵒᵖ) :
    RegularZ ((singularNis D G P E C A R S T q).obj j) := by
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have h := RegularZ.of_mono (T.reduced q).iso.hom (regularZ_reduced A R q)
  have hs : RegularZ ((T.singular q).object.obj j).obj := by
    apply RegularZ.of_mono ((T.singular q).degreeIso j).hom
    apply regularZ_functor
    intro U
    exact h.map ((evaluation _ _).obj _)
  apply RegularZ.of_mono (S.underlyingIso.app ((T.singular q).object.obj j)).hom
  apply RegularZ.map _ (presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ))
  apply regularZ_functor
  intro U
  exact hs.map ((evaluation _ _).obj _)

private theorem regularZ_tate (q n : ℤ) :
    RegularZ ((tateComplex D G P E C A R S T q).X n) := by
  unfold tateComplex
  split
  · let K := (AlgebraicTopology.alternatingFaceMapComplex _).obj
      (singularNis D G P E C A R S T q.toNat)
    let i := n + -(q.toNat : ℤ)
    change RegularZ ((K.extend negativeEmbedding).X i)
    by_cases hi : ∃ m, negativeEmbedding.f m = i
    · obtain ⟨m, hm⟩ := hi
      exact RegularZ.of_mono (K.extendXIso negativeEmbedding hm).hom
        (regularZ_singular (S := S) (T := T) q.toNat (op ⦋m⦌))
    · exact fun _ _ => (K.isZero_extend_X _ _ (not_exists.mp hi)).mono _
  · exact fun _ _ => ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)).mono _

private theorem tateTermFlat (q n : ℤ) (U : (SmoothScheme k)ᵒᵖ) :
    Module.Flat ℤ (((tateComplex D G P E C A R S T q).X n).obj.obj U) := by
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have h := (regularZ_tate (S := S) (T := T) q n).map
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj U)
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact (regularZ_module _).mp h

end Tate

private def SeqExact {V : Type*} [Category* V] [HasZeroMorphisms V]
    {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact

section Coefficients

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

private theorem forgetSheafification (k : Type) [Field k] :
    (nisnevichTopology (k := k)).PreservesSheafification (forget (ModuleCat.{1} ℤ)) := by
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  let : PreservesColimitsOfSize.{1, 1} (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} ℤ
  let : PreservesFilteredColimits (forget (ModuleCat.{1} ℤ)) :=
    comp_preservesFilteredColimits.{1, 1} (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
      (forget AddCommGrpCat.{1})
  infer_instance

private theorem constSurj {X Y : ModuleCat.{1} ℤ} (p : X ⟶ Y) (hp : Epi p)
    (U : (SmoothScheme k)ᵒᵖ) :
    Epi (((constantSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).map p).hom.app U) := by
  let J := nisnevichTopology (k := k)
  have := forgetSheafification k
  let F := forget (ModuleCat.{1} ℤ)
  let e := constantCommuteCompose J F
  have h : Function.Surjective (F.map p) := (ModuleCat.epi_iff_surjective p).mp hp
  obtain ⟨s, hs⟩ := h.hasRightInverse
  let r : F.obj Y ⟶ F.obj X := TypeCat.ofHom s
  have hr : r ≫ F.map p = 𝟙 _ := by ext y; exact hs y
  let t := e.hom.app Y ≫ (constantSheaf J (Type 1)).map r ≫ e.inv.app X
  have ht : t ≫ (constantSheaf J (ModuleCat.{1} ℤ) ⋙ sheafCompose J F).map p = 𝟙 _ := by
    unfold t
    rw [Category.assoc, Category.assoc, ← e.inv.naturality p, Functor.comp_map,
      ← Category.assoc _ _ (e.inv.app Y), ← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
    change e.hom.app Y ≫ 𝟙 _ ≫ e.inv.app Y = 𝟙 _
    rw [Category.id_comp, e.hom_inv_id_app]
  rw [ModuleCat.epi_iff_surjective]
  intro y
  refine ⟨t.hom.app U y, ?_⟩
  exact congrArg (fun a => a.hom.app U y) ht

private theorem constExact (s : ShortComplex (ModuleCat.{1} ℤ)) (hs : s.ShortExact)
    (U : (SmoothScheme k)ᵒᵖ) :
    (s.map ((constantSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)) ⋙
      (sheafSections _ _).obj U)).ShortExact := by
  let J := nisnevichTopology (k := k)
  let t := s.map (Functor.const (SmoothScheme k)ᵒᵖ ⋙ presheafToSheaf J (ModuleCat.{1} ℤ))
  have ht : t.ShortExact := hs.map_of_exact _
  let L := sheafToPresheaf J (ModuleCat.{1} ℤ) ⋙ (evaluation _ _).obj U
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have := ht.mono_f
  change (t.map L).ShortExact
  exact ShortComplex.ShortExact.mk' (ht.exact.map_of_mono_of_preservesKernel L ht.mono_f
    inferInstance) (L.map_mono t.f) (constSurj s.g hs.epi_g U)

private theorem SeqExact.transport {V : Type*} [Category* V] [HasZeroMorphisms V]
    {X Y Z X' Y' Z' : V} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') (e : f ≫ b.hom = a.hom ≫ f')
    (d : g ≫ c.hom = b.hom ≫ g') (h : SeqExact f' g') : SeqExact f g := by
  obtain ⟨z, he⟩ := h
  have hz : f ≫ g = 0 := by
    rw [← cancel_mono c.hom, Category.assoc, d, ← Category.assoc, e, Category.assoc,
      z, comp_zero, zero_comp]
  exact ⟨hz, (ShortComplex.shortExact_iff_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk f g hz) (S₂ := ShortComplex.mk f' g' z)
      a b c e.symm d.symm)).mpr he⟩

private theorem seqExact_sectionwise {V : Type*} [Category* V]
    {X Y Z : V ⥤ ModuleCat.{1} ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ U, SeqExact (f.app U) (g.app U)) : SeqExact f g := by
  let : HasLimits (ModuleCat.{1} ℤ) := ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}
  have hz : f ≫ g = 0 := NatTrans.ext (funext fun U => (h U).choose)
  let s := ShortComplex.mk f g hz
  have hs (U : V) : (s.map ((evaluation _ _).obj U)).ShortExact := (h U).choose_spec
  have (U : V) : Mono (f.app U) := (hs U).mono_f
  have (U : V) : Epi (g.app U) := (hs U).epi_g
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app f)
    (NatTrans.epi_of_epi_app g)⟩
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext U
  have hh := (ShortComplex.exact_iff_isZero_homology _).mp (hs U).exact
  exact (hh.of_iso (s.mapHomologyIso ((evaluation _ _).obj U)).symm).eq_of_src _ _

-- This is the integer-module structure used by `NisTensorSystem.termIso`.
private def tensorMap (M : ModuleCat.{1} ℤ) {X Y : ModuleCat.{1} ℤ} (f : X ⟶ Y) :
    ModuleCat.of ℤ (TensorProduct ℤ M X) ⟶ ModuleCat.of ℤ (TensorProduct ℤ M Y) :=
  ModuleCat.ofHom (LinearMap.lTensor M f.hom).toAddMonoidHom.toIntLinearMap

private theorem tensorMap_exact (M : ModuleCat.{1} ℤ) [Module.Flat ℤ M]
    (s : ShortComplex (ModuleCat.{1} ℤ)) (hs : s.ShortExact) :
    SeqExact (tensorMap M s.f) (tensorMap M s.g) := by
  have he := Module.Flat.lTensor_exact M
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact s).mp hs.exact)
  have hz : tensorMap M s.f ≫ tensorMap M s.g = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext he.apply_apply_eq_zero
  exact ⟨hz, ModuleCat.shortComplex_shortExact _ he
    (Module.Flat.lTensor_preserves_injective_linearMap s.f.hom
      ((ModuleCat.mono_iff_injective _).mp hs.mono_f))
    (LinearMap.lTensor_surjective M ((ModuleCat.epi_iff_surjective _).mp hs.epi_g))⟩

variable (N : NisTensorSystem k) (F : NisModules (k := k))

private theorem tensorRaw_eq {X Y : NisModules (k := k)} (f : X ⟶ Y)
    (U : (SmoothScheme k)ᵒᵖ) :
    (N.rawMap F F X Y (𝟙 F) f).app U ≫ (N.termIso F Y U).hom =
      (N.termIso F X U).hom ≫ tensorMap (F.obj.obj U) (f.hom.app U) := by
  rw [← cancel_epi (N.termIso F X U).inv, Iso.inv_hom_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y => exact N.rawMap_eq F F X Y (𝟙 F) f U x y

private theorem tensorSheaf_eq {X Y : NisModules (k := k)} (f : X ⟶ Y) :
    (N.functor.obj F).map f ≫ (N.objectIso F Y).hom = (N.objectIso F X).hom ≫
      (presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).map
        (N.rawMap F F X Y (𝟙 F) f) := by
  simpa only [N.functor.map_id, NatTrans.id_app, Category.id_comp] using
    N.map_eq F F X Y (𝟙 F) f

private theorem tensorConstantExact (h : ∀ U, Module.Flat ℤ (F.obj.obj U))
    (s : ShortComplex (ModuleCat.{1} ℤ)) (hs : s.ShortExact) :
    SeqExact ((N.functor.obj F).map ((constantSheaf _ _).map s.f))
      ((N.functor.obj F).map ((constantSheaf _ _).map s.g)) := by
  let L := constantSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  let a := N.rawMap F F _ _ (𝟙 F) (L.map s.f)
  let b := N.rawMap F F _ _ (𝟙 F) (L.map s.g)
  have hab : SeqExact a b := by
    apply seqExact_sectionwise
    intro U
    have ht := @tensorMap_exact (F.obj.obj U) (h U) _ (constExact s hs U)
    exact SeqExact.transport (N.termIso F (L.obj s.X₁) U) (N.termIso F (L.obj s.X₂) U)
      (N.termIso F (L.obj s.X₃) U) (tensorRaw_eq N F (L.map s.f) U)
      (tensorRaw_eq N F (L.map s.g) U) ht
  obtain ⟨z, he⟩ := hab
  let J := presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  exact SeqExact.transport (N.objectIso F _) (N.objectIso F _) (N.objectIso F _)
    (tensorSheaf_eq N F (L.map s.f)) (tensorSheaf_eq N F (L.map s.g))
    ⟨((ShortComplex.mk a b z).map J).zero, he.map_of_exact J⟩

end Coefficients

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G] [CorrespondenceAdditivity D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D G P E} {A : StandardSchemes P}
  {R : RepresentableSystem D G} {S : TransferSheafificationModel D G}
  {T : CycleComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R)} {N : NisTensorSystem k}
  (B : CoefficientComplexSystem (D := D) (G := G) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)

private theorem coefficientTermExact (q n : ℤ) (s : ShortComplex (ModuleCat.{1} ℤ))
    (hs : s.ShortExact)
    (h : ∀ U, Module.Flat ℤ (((tateComplex D G P E C A R S T q).X n).obj.obj U)) :
    SeqExact ((firstMap B s q).f n) ((secondMap B s q).f n) := by
  exact SeqExact.transport (B.termIso s.X₁ q n) (B.termIso s.X₂ q n) (B.termIso s.X₃ q n)
    (B.coefficient_eq _ _ s.f q n) (B.coefficient_eq _ _ s.g q n)
    (tensorConstantExact N _ h s hs)

private theorem seqExact_complex {V : Type*} [Category* V] [Abelian V]
    {X Y Z : CochainComplex V ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (he : ∀ n, SeqExact (f.f n) (g.f n)) : SeqExact f g := by
  have hz : f ≫ g = 0 := HomologicalComplex.hom_ext _ _ (fun n => (he n).choose)
  exact ⟨hz, HomologicalComplex.shortExact_of_degreewise_shortExact (ShortComplex.mk f g hz)
    (fun n => (he n).choose_spec)⟩

private theorem coefficientConeSource_of_shortExact (q : ℤ)
    (s : ShortComplex (ModuleCat.{1} ℤ)) (hs : s.ShortExact) :
    CoefficientConeSource B s q := by
  obtain ⟨hz, hex⟩ := seqExact_complex (firstMap B s q) (secondMap B s q)
    (fun n => coefficientTermExact B q n s hs (tateTermFlat (T := T) (S := S) q n))
  refine ⟨hz, ?_⟩
  change QuasiIso (CochainComplex.mappingCone.descShortComplex
    (ShortComplex.mk (firstMap B s q) (secondMap B s q) hz))
  exact CochainComplex.mappingCone.quasiIso_descShortComplex hex

/-- For a prime ℓ, a weight $q \in \mathbb{Z}$ and the given coefficient complex system `B` (over a
field $k$, with Nisnevich sheafification and the correspondence laws and additivity): both
coefficient sequences $\mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/\ell$ (multiplication by ℓ,
reduction) and $\mathbb{Z}/\ell \to \mathbb{Z}/\ell^2 \to \mathbb{Z}/\ell$ ($n \mapsto \ell n$,
reduction) induce maps of weight-$q$ motivic complexes with zero composite, and the comparison map
from the mapping cone of the first map to the complex of the third term is a quasi-isomorphism. -/
theorem motivicCoefficientSequenceCones (ell : ℕ) [Fact ell.Prime] (q : ℤ) :
  CoefficientConeSource B (integralSequence ell) q ∧ CoefficientConeSource B (modSequence ell) q :=
  ⟨coefficientConeSource_of_shortExact B q _ (integralCoefficientSequenceExact ell),
    coefficientConeSource_of_shortExact B q _ (modCoefficientSequenceExact ell)⟩

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted
