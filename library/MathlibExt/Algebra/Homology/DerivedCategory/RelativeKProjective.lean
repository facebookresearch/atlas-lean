/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.PointwiseLeftDerived
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import MathlibExt.Algebra.Homology.ShortComplex.KernelSequence

/-!
# Complexes that are K-projective relative to a family of objects

Let `E` be a family of objects of a preadditive category `C`. A cochain complex `K` in `C` is
acyclic relative to `E` (`CochainComplex.IsHomAcyclic`) if the complexes of abelian groups
`Hom(E i, K)` are acyclic. A cochain complex `P` is K-projective relative to `E`
(`CochainComplex.IsRelativelyKProjective`) if every morphism from `P` to a complex that is acyclic
relative to `E` is homotopic to zero.

## Main results

* `CochainComplex.hasLeftDerivedFunctor_of_isRelativelyKProjective`: if `C` is a Grothendieck
  abelian category and `E` is a small separating family, then an additive functor defined on `C`
  has a total left derived functor on unbounded complexes as soon as it sends the acyclic
  complexes that are K-projective relative to `E` to acyclic complexes.
* `CochainComplex.IsRelativelyKProjective.exists_d_comp_eq`: an exactness property of the
  morphisms from a relatively K-projective complex to an object in the image of a right adjoint.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex Opposite

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C]

section Definitions

variable [Preadditive C] {ι : Type*}

/-- A cochain complex `K` in a preadditive category is acyclic relative to a family `E` of objects
if, for every index `i`, the cochain complex of abelian groups `Hom(E i, K)` is acyclic. -/
def IsHomAcyclic (E : ι → C) (K : CochainComplex C ℤ) : Prop :=
  ∀ i, (((preadditiveCoyoneda.obj (op (E i))).mapHomologicalComplex (.up ℤ)).obj K).Acyclic

/-- A cochain complex `K` in a preadditive category is acyclic relative to a family `E` of objects
if and only if, for all `i` and `n`, every morphism from `E i` to `K.X (n + 1)` that is killed by
the differential factors through the differential `K.d n (n + 1)`. -/
lemma isHomAcyclic_iff (E : ι → C) (K : CochainComplex C ℤ) :
    IsHomAcyclic E K ↔ ∀ (i : ι) (n : ℤ) (z : E i ⟶ K.X (n + 1)),
      z ≫ K.d (n + 1) (n + 1 + 1) = 0 → ∃ y : E i ⟶ K.X n, y ≫ K.d n (n + 1) = z := by
  have h (i : ι) (n : ℤ) := exactAt_iff'
    (((preadditiveCoyoneda.obj (op (E i))).mapHomologicalComplex (.up ℤ)).obj K)
    n (n + 1) (n + 1 + 1) (by simp) (by simp)
  constructor
  · exact fun hK i n ↦ (ShortComplex.ab_exact_iff _).1 ((h i n).1 (hK i (n + 1)))
  · intro hK i m
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    exact (h i n).2 ((ShortComplex.ab_exact_iff _).2 (hK i n))

/-- A cochain complex `P` in a preadditive category is K-projective relative to a family `E` of
objects if every morphism from `P` to a cochain complex that is acyclic relative to `E` is homotopic
to zero. -/
def IsRelativelyKProjective (E : ι → C) : ObjectProperty (CochainComplex C ℤ) :=
  fun P ↦ ∀ ⦃K : CochainComplex C ℤ⦄ (f : P ⟶ K), IsHomAcyclic E K → Nonempty (Homotopy f 0)

/-- The morphism of complexes given by the unit of an adjunction. -/
private def unitMap {D : Type*} [Category* D] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [G.Additive] (adj : F ⊣ G) (P : CochainComplex C ℤ) :
    P ⟶ ((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj P where
  f n := adj.unit.app (P.X n)
  comm' i j _ := (adj.unit.naturality (P.d i j)).symm

/-- Let `F ⊣ G` be an adjunction between additive functors and let `P` be a cochain complex that is
K-projective relative to a family `E` of objects. If the complex `G(F(P))` is acyclic relative to
`E`, then every morphism from `P.X n` to an object `G.obj X` that is killed by the differential
into `P.X n` factors through the differential out of `P.X n`. -/
theorem IsRelativelyKProjective.exists_d_comp_eq {D : Type*} [Category* D] [Preadditive D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G) {E : ι → C}
    {P : CochainComplex C ℤ} (hP : IsRelativelyKProjective E P)
    (hP' : IsHomAcyclic E (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj P))
    {m n k : ℤ} (hmn : m + 1 = n) (hnk : n + 1 = k) {X : D} (v : P.X n ⟶ G.obj X)
    (hv : P.d m n ≫ v = 0) : ∃ w : P.X k ⟶ G.obj X, P.d n k ≫ w = v := by
  obtain ⟨h⟩ := hP (unitMap adj P) hP'
  let v' := (adj.homEquiv _ _).symm v
  have hv' : F.map (P.d m n) ≫ v' = 0 := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hv, Adjunction.homEquiv_counit, F.map_zero,
      zero_comp]
  have h₁ := h.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n k from hnk),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m n from hmn)] at h₁
  have h₂ : v = (unitMap adj P).f n ≫ G.map v' :=
    ((adj.homEquiv _ _).apply_symm_apply v).symm.trans (adj.homEquiv_unit _ _ _)
  have h₃ : G.map (F.map (P.d m n)) ≫ G.map v' = 0 := by rw [← G.map_comp, hv', G.map_zero]
  refine ⟨h.hom k n ≫ G.map v', ?_⟩
  conv_rhs => rw [h₂, h₁]
  simp [h₃]

end Definitions

variable [Abelian C]

section Orthogonal

variable {ι : Type*} (E : ι → C)

/-- The class of complexes acyclic relative to `E`, in the homotopy category. -/
private def homAcyclic : ObjectProperty (HomotopyCategory C (.up ℤ)) := fun K ↦
  ∀ i, (HomotopyCategory.subcategoryAcyclic AddCommGrpCat.{v}).inverseImage
    ((preadditiveCoyoneda.obj (op (E i))).mapHomotopyCategory (.up ℤ)) K

private instance instIsStableUnderShiftHomAcyclic : (homAcyclic E).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hK i ↦ ObjectProperty.le_shift _ n _ (hK i)⟩

private lemma homAcyclic_quotient_iff (K : CochainComplex C ℤ) :
    homAcyclic E ((HomotopyCategory.quotient _ _).obj K) ↔ IsHomAcyclic E K :=
  forall_congr' fun _ ↦ HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _

private lemma isRelativelyKProjective_iff (P : CochainComplex C ℤ) :
    IsRelativelyKProjective E P ↔
      (homAcyclic E).leftOrthogonal ((HomotopyCategory.quotient _ _).obj P) := by
  constructor
  · intro hP K f hK
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨h⟩ := hP f ((homAcyclic_quotient_iff E K).1 hK)
    rw [HomotopyCategory.eq_of_homotopy f 0 h, Functor.map_zero]
  · exact fun hP K f hK ↦ ⟨HomotopyCategory.homotopyOfEq _ _
      ((hP _ ((homAcyclic_quotient_iff E K).2 hK)).trans (Functor.map_zero _ _ _).symm)⟩

private lemma acyclic_mappingCone_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    (mappingCone f).Acyclic ↔ QuasiIso f := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).symm

variable {E} in
private lemma IsRelativelyKProjective.mappingCone {P₁ P₂ : CochainComplex C ℤ} (f : P₁ ⟶ P₂)
    (h₁ : IsRelativelyKProjective E P₁) (h₂ : IsRelativelyKProjective E P₂) :
    IsRelativelyKProjective E (mappingCone f) := by
  rw [isRelativelyKProjective_iff] at h₁ h₂ ⊢
  exact (homAcyclic E).leftOrthogonal.ext_of_isTriangulatedClosed₃ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) h₁ h₂

end Orthogonal

section Generators

variable {ι : Type w} (E : ι → C)

/-- The inclusion of the complex `X` in degree `n + 1` into the complex `𝟙 : X ⟶ X` in degrees
`n` and `n + 1`. -/
private noncomputable def sphereInclusion (X : C) (n : ℤ) :
    (single C (.up ℤ) (n + 1)).obj X ⟶
      double (𝟙 X) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) :=
  mkHomFromSingle (doubleXIso₁ (𝟙 X) _ (by simp)).inv (by
    intro k hk
    rw [double_d_eq_zero₀ _ _ _ _ (by simp), comp_zero])

private instance instMonoSphereInclusion (X : C) (n : ℤ) : Mono (sphereInclusion X n) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : i = n + 1
  · subst hi
    rw [sphereInclusion, mkHomFromSingle_f]
    infer_instance
  · exact (isZero_single_obj_X _ _ _ _ hi).mono _

/-- The morphisms `sphereInclusion (E i) n`. -/
private def generators : MorphismProperty (CochainComplex C ℤ) :=
  .ofHoms (fun q : ι × ℤ ↦ sphereInclusion (E q.1) q.2)

private lemma generators_rlp_iff {L K : CochainComplex C ℤ} (p : L ⟶ K) :
    (generators E).rlp p ↔ ∀ (i : ι) (n : ℤ) (z : E i ⟶ L.X (n + 1)) (x : E i ⟶ K.X n),
      z ≫ L.d (n + 1) (n + 1 + 1) = 0 → x ≫ K.d n (n + 1) = z ≫ p.f (n + 1) →
        ∃ y : E i ⟶ L.X n, y ≫ L.d n (n + 1) = z ∧ y ≫ p.f n = x := by
  constructor
  · intro hp i n z x hz hx
    have : HasLiftingProperty (sphereInclusion (E i) n) p := hp _ ⟨(i, n)⟩
    have hz' : ∀ k, (ComplexShape.up ℤ).Rel (n + 1) k → z ≫ L.d (n + 1) k = 0 := by
      rintro k rfl
      exact hz
    have sq : CommSq (mkHomFromSingle z hz') (sphereInclusion (E i) n) p
        (mkHomFromDouble (f := 𝟙 (E i)) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)
          (by simp) x (z ≫ p.f (n + 1)) (by simpa using hx) (by
            intro k hk
            rw [Category.assoc, p.comm, reassoc_of% (hz' k hk), zero_comp])) := ⟨by
      ext
      simp [sphereInclusion]⟩
    refine ⟨(doubleXIso₀ (𝟙 (E i)) _).inv ≫ sq.lift.f n, ?_, ?_⟩
    · have h := congr_arg (fun g ↦ g.f (n + 1)) sq.fac_left
      dsimp [sphereInclusion] at h
      simp only [mkHomFromSingle_f, Category.assoc, Iso.cancel_iso_hom_left] at h
      refine Eq.trans ?_ h
      rw [Category.assoc, sq.lift.comm, double_d _ _ (by simp)]
      simp
      rfl
    · have h := congr_arg (fun g ↦ g.f n) sq.fac_right
      dsimp at h
      rw [Category.assoc, h]
      simp
  · intro hp _ _ _ hf
    obtain ⟨⟨i, n⟩⟩ := hf
    constructor
    intro t b sq
    have w : t ≫ p = sphereInclusion (E i) n ≫ b := sq.w
    let z : E i ⟶ L.X (n + 1) := (singleObjXSelf (.up ℤ) (n + 1) (E i)).inv ≫ t.f (n + 1)
    let x : E i ⟶ K.X n := (doubleXIso₀ (𝟙 (E i)) _).inv ≫ b.f n
    have hz : z ≫ L.d (n + 1) (n + 1 + 1) = 0 := by
      dsimp [z]
      rw [Category.assoc, t.comm, single_obj_d, zero_comp, comp_zero]
    have hw := congr_arg (fun g ↦ g.f (n + 1)) w
    dsimp [sphereInclusion] at hw
    simp only [mkHomFromSingle_f, Category.assoc] at hw
    obtain ⟨y, hy₁, hy₂⟩ := hp i n z x hz (by
      dsimp [x, z]
      rw [Category.assoc, Category.assoc, hw, b.comm, double_d _ _ (by simp)]
      simp)
    refine ⟨⟨⟨mkHomFromDouble _ (by simp) y z (by simpa using hy₁) (by rintro k rfl; exact hz),
      ?_, ?_⟩⟩⟩
    · ext
      simp [sphereInclusion, z]
    · ext
      · simp [hy₂, x]
      · simp only [comp_f, mkHomFromDouble_f₁, z, Category.assoc, hw]
        simp

open HomComplex in
private lemma generators_rlp_fst {K : CochainComplex C ℤ} (hK : IsHomAcyclic E K) :
    (generators E).rlp (mappingCocone.fst (𝟙 K)) := by
  rw [isHomAcyclic_iff] at hK
  rw [generators_rlp_iff]
  intro i n z x hz hx
  have hinr (p q r : ℤ) (hpq : p + 1 = q) (hqr : q + 1 = r) :
      (mappingCocone.inr (𝟙 K)).1.v p q hpq ≫ (mappingCocone (𝟙 K)).d q r =
        - K.d p q ≫ (mappingCocone.inr (𝟙 K)).1.v q r hqr := by
    have h := Cochain.congr_v ((mappingCocone.inr (𝟙 K)).δ_eq_zero 2) p r (by lia)
    rw [δ_v 1 2 rfl _ p r (by lia) q q (by lia) hpq] at h
    simpa [Int.negOnePow_even 2 ⟨1, rfl⟩, add_eq_zero_iff_eq_neg] using h
  let w := z - x ≫ (mappingCocone.inl (𝟙 K)).v n n (add_zero n) ≫ (mappingCocone (𝟙 K)).d n (n + 1)
  have hw₁ : w ≫ (mappingCocone.fst (𝟙 K)).f (n + 1) = 0 := by
    dsimp only [w]
    rw [Preadditive.sub_comp, ← hx]
    simp only [Category.assoc, ← (mappingCocone.fst (𝟙 K)).comm,
      mappingCocone.inl_v_fst_f_assoc, sub_self]
  have hw₂ : w ≫ (mappingCocone (𝟙 K)).d (n + 1) (n + 1 + 1) = 0 := by
    simp [w, hz]
  have hw₃ : w = (w ≫ (mappingCocone.snd (𝟙 K)).v (n + 1) n (by lia)) ≫
      (mappingCocone.inr (𝟙 K)).1.v n (n + 1) rfl := by
    conv_lhs => rw [← Category.comp_id w, ← mappingCocone.id_X (𝟙 K) (n + 1) n (by lia)]
    simp [reassoc_of% hw₁]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨c, hc⟩ := hK i m (w ≫ (mappingCocone.snd (𝟙 K)).v (m + 1 + 1) (m + 1) (by lia)) (by
    have h := hw₂
    rw [hw₃, Category.assoc, hinr _ _ _ rfl rfl] at h
    have h' := h =≫ (mappingCocone.snd (𝟙 K)).v (m + 1 + 1 + 1) (m + 1 + 1) (by lia)
    simpa using h')
  refine ⟨x ≫ (mappingCocone.inl (𝟙 K)).v (m + 1) (m + 1) (add_zero _) -
    c ≫ (mappingCocone.inr (𝟙 K)).1.v m (m + 1) rfl, ?_, ?_⟩
  · have : (c ≫ (mappingCocone.inr (𝟙 K)).1.v m (m + 1) rfl) ≫
        (mappingCocone (𝟙 K)).d (m + 1) (m + 1 + 1) = - w := by
      rw [Category.assoc, hinr _ _ _ rfl rfl, hw₃, ← hc]
      simp
    rw [Preadditive.sub_comp, this]
    simp [w]
  · simp

open HomComplex in
private lemma isRelativelyKProjective_of_llp {Z P : CochainComplex C ℤ} (hZ : IsZero Z)
    (i : Z ⟶ P) (hi : (generators E).rlp.llp i) : IsRelativelyKProjective E P := by
  intro K g hK
  have := hi _ (generators_rlp_fst E hK)
  have sq : CommSq 0 i (mappingCocone.fst (𝟙 K)) g := ⟨hZ.eq_of_src _ _⟩
  have h : Homotopy (mappingCocone.fst (𝟙 K)) 0 := (Cochain.equivHomotopy _ _).symm
    ⟨- mappingCocone.descCochain (𝟙 K) 0 (Cochain.ofHom (𝟙 K)) (by simp), by
      rw [δ_neg, mappingCocone.δ_descCochain _ _ _ _ 1 (by simp)]
      simp⟩
  exact ⟨(Homotopy.ofEq sq.fac_right.symm).trans ((h.compLeft sq.lift).trans (.ofEq comp_zero))⟩

variable {E} (hE : (ObjectProperty.ofObj E).IsSeparating)

include hE in
private lemma epi_of_forall_lift {X Y : C} (p : X ⟶ Y)
    (hp : ∀ i (y : E i ⟶ Y), ∃ x, x ≫ p = y) : Epi p := by
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z g hg
  apply hE
  rintro _ ⟨i⟩ y
  obtain ⟨x, rfl⟩ := hp i y
  simp [hg]

include hE in
private lemma IsHomAcyclic.acyclic {K : CochainComplex C ℤ} (hK : IsHomAcyclic E K) :
    K.Acyclic := by
  rw [isHomAcyclic_iff] at hK
  intro n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  rw [K.exactAt_iff' m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.exact_iff_epi_toCycles]
  refine epi_of_forall_lift hE _ fun i y ↦ ?_
  obtain ⟨x, hx⟩ := hK i m (y ≫ (K.sc' m (m + 1) (m + 1 + 1)).iCycles) (by
    have := (K.sc' m (m + 1) (m + 1 + 1)).iCycles_g
    dsimp at this
    simp [this])
  refine ⟨x, ?_⟩
  rw [← cancel_mono (K.sc' m (m + 1) (m + 1 + 1)).iCycles]
  simpa using hx

include hE in
private lemma quasiIso_of_generators_rlp {L K : CochainComplex C ℤ} (p : L ⟶ K)
    (hp : (generators E).rlp p) : QuasiIso p := by
  rw [generators_rlp_iff] at hp
  have hp₀ (i : ι) (n : ℤ) (x : E i ⟶ K.X n) : ∃ y, y ≫ p.f n = x := by
    obtain ⟨z, hz, hz'⟩ := hp i (n + 1) 0 (x ≫ K.d n (n + 1)) (by simp) (by simp)
    obtain ⟨y, hy, hy'⟩ := hp i n z x hz hz'.symm
    exact ⟨y, hy'⟩
  have : Epi p := HomologicalComplex.epi_of_epi_f _ fun n ↦ epi_of_forall_lift hE _ (hp₀ · n)
  rw [HomologicalComplex.quasiIso_iff_acyclic_kernel]
  refine IsHomAcyclic.acyclic hE ((isHomAcyclic_iff _ _).2 fun i n z hz ↦ ?_)
  obtain ⟨y, hy, hy'⟩ := hp i n (z ≫ (kernel.ι p).f (n + 1)) 0 (by
    rw [Category.assoc, (kernel.ι p).comm, reassoc_of% hz, zero_comp]) (by
    rw [zero_comp, Category.assoc, ← comp_f, kernel.condition, zero_f, comp_zero])
  let hk := KernelFork.mapIsLimit _ (kernelIsKernel p) (HomologicalComplex.eval C (.up ℤ) n)
  obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hk y hy'
  refine ⟨t, ?_⟩
  have : Mono ((kernel.ι p).f (n + 1)) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval C (.up ℤ) (n + 1)).map (kernel.ι p)))
  rw [← cancel_mono ((kernel.ι p).f (n + 1)), ← hy, Category.assoc, ← (kernel.ι p).comm,
    ← Category.assoc]
  congr 1

end Generators

section LeftDerived

variable {ι : Type w} (E : ι → C) [IsGrothendieckAbelian.{w} C]

open MorphismProperty in
private instance instHasSmallObjectArgumentGenerators :
    HasSmallObjectArgument.{w} (generators E) := by
  let S (q : ι × ℤ) := Subobject ((single C (.up ℤ) (q.2 + 1)).obj (E q.1))
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} S
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { isSmall := by dsimp only [generators]; infer_instance
      preservesColimit {A B X Y} i hi f hf := by
        let hf' : (monomorphisms (CochainComplex C ℤ)).TransfiniteCompositionOfShape
            κ.ord.ToType f :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem j hj := by
              have := (hf.attachCells j hj).pushouts_coproducts
              rw [ofHoms_homFamily] at this
              refine (?_ : _ ≤ monomorphisms _) _ this
              simp only [pushouts_le_iff, coproducts_le_iff]
              rintro _ _ _ ⟨q⟩
              exact inferInstanceAs (Mono (sphereInclusion _ _)) }
        have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hf'.F.map φ) := hf'.mem_map φ
        apply IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono (Y := hf'.F) (κ := κ)
        obtain ⟨q⟩ := hi
        exact hκ q }⟩

/-- The functor that sends a complex `K` to the morphism `0 ⟶ K`. -/
private noncomputable def zeroArrow : CochainComplex C ℤ ⥤ Arrow (CochainComplex C ℤ) where
  obj K := Arrow.mk (0 : (HasZeroObject.zero' _).zero ⟶ K)
  map f := Arrow.homMk (𝟙 _) f

/-- The factorization of `0 ⟶ K` given by the small object argument for `generators E`. -/
private noncomputable def factorization :
    MorphismProperty.FunctorialFactorizationData (generators E).rlp.llp (generators E).rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- The inclusion of the relatively K-projective complexes, with the quasi-isomorphisms. -/
private def localizerMorphism :
    LocalizerMorphism ((quasiIso C (.up ℤ)).inverseImage (IsRelativelyKProjective E).ι)
      (quasiIso C (.up ℤ)) where
  functor := (IsRelativelyKProjective E).ι
  map := le_rfl

variable {E} (hE : (ObjectProperty.ofObj E).IsSeparating)

include hE in
private lemma isLeftDerivabilityStructure_localizerMorphism :
    (localizerMorphism E).IsLeftDerivabilityStructure := by
  rw [LocalizerMorphism.isLeftDerivabilityStructure_iff_op]
  have : (localizerMorphism E).op.functor.Full :=
    inferInstanceAs (IsRelativelyKProjective E).ι.op.Full
  have : (localizerMorphism E).op.functor.Faithful :=
    inferInstanceAs (IsRelativelyKProjective E).ι.op.Faithful
  exact (localizerMorphism E).op.isRightDerivabilityStructure_of_functorial_resolutions
    (ρ := ((IsRelativelyKProjective E).lift (zeroArrow ⋙ (factorization E).Z)
      fun K ↦ isRelativelyKProjective_of_llp E (isZero_zero _) _
        ((factorization E).hi (zeroArrow.obj K))).op)
    (NatTrans.op (Functor.whiskerLeft zeroArrow (factorization E).p :
      zeroArrow ⋙ (factorization E).Z ⟶ 𝟭 (CochainComplex C ℤ)))
    (fun K ↦ quasiIso_of_generators_rlp hE _ ((factorization E).hp _)) rfl

include hE in
/-- Let `C` be a Grothendieck abelian category with a small separating family `E`, and let
`T : C ⥤ D` be an additive functor to an abelian category. If `T` sends every acyclic cochain
complex that is K-projective relative to `E` to an acyclic cochain complex, then `T` has a total
left derived functor on unbounded cochain complexes: the functor `K ↦ T(K)` from cochain complexes
in `C` to the derived category of `D` has a left derived functor with respect to the
quasi-isomorphisms. -/
theorem hasLeftDerivedFunctor_of_isRelativelyKProjective {D : Type*} [Category* D] [Abelian D]
    [HasDerivedCategory D] (T : C ⥤ D) [T.Additive]
    (hT : ∀ P : CochainComplex C ℤ, IsRelativelyKProjective E P → P.Acyclic →
      ((T.mapHomologicalComplex (.up ℤ)).obj P).Acyclic) :
    (T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
      (quasiIso C (.up ℤ)) := by
  have := isLeftDerivabilityStructure_localizerMorphism hE
  have h : ((quasiIso C (.up ℤ)).inverseImage (IsRelativelyKProjective E).ι).IsInvertedBy
      ((localizerMorphism E).functor ⋙ T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
    intro P₁ P₂ f hf
    change IsIso (DerivedCategory.Q.map ((T.mapHomologicalComplex (.up ℤ)).map f.hom))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, ← acyclic_mappingCone_iff]
    exact fun n ↦ (hT _ (P₁.property.mappingCone f.hom P₂.property)
      ((acyclic_mappingCone_iff _).2 hf) n).of_iso (mappingCone.mapHomologicalComplexIso f.hom T)
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ h
  have := ((localizerMorphism E).hasPointwiseLeftDerivedFunctor_iff_of_isLeftDerivabilityStructure
    (T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)).2 this
  infer_instance

end LeftDerived

end CochainComplex
