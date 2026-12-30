/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjective
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Right derived functors computed by an adapted class of objects

The right derived functor of a left exact functor on the unbounded derived category is computed by
the bounded below complexes whose terms belong to a class of objects adapted to the functor
(`isIso_unit_of_adapted`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

namespace MathlibExt.RightDerivedKInjective

universe w v u v' u' wC wD

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

/-- **Class of objects adapted to a functor.** Let `G` be a functor from an abelian category to a
category. A class `F` of objects of the abelian category is adapted to `G` if it contains the zero
objects and the biproduct of any two of its members, contains the third object of every short exact
sequence whose first two objects it contains, and if `G` sends the second map of every short exact
sequence with first object in `F` to an epimorphism. -/
structure IsAdapted (G : C ⥤ D) (F : ObjectProperty C) : Prop where
  zero : ∀ X, IsZero X → F X
  biprod : ∀ X Y, F X → F Y → F (X ⊞ Y)
  quot : ∀ S : ShortComplex C, S.ShortExact → F S.X₁ → F S.X₂ → F S.X₃
  epi : ∀ S : ShortComplex C, S.ShortExact → F S.X₁ → Epi (G.map S.g)

namespace IsAdapted

variable {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G] {F : ObjectProperty C}
  [F.IsClosedUnderIsomorphisms]

-- The short exact sequence of cycles of an acyclic complex.
@[simps]
noncomputable def cyclesSC (K : CochainComplex C ℤ) (i j : ℤ) (_ : i + 1 = j) : ShortComplex C where
  X₁ := K.cycles i
  X₂ := K.X i
  X₃ := K.cycles j
  f := K.iCycles i
  g := K.toCycles i j
  zero := by rw [← cancel_mono (K.iCycles j)]; simp

omit [G.Additive] in
lemma cyclesSC_shortExact (K : CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j) (hK : K.ExactAt j) :
    (cyclesSC K i j h).ShortExact := by
  have h1 : Epi (K.toCycles i j) :=
    Preadditive.epi_of_isZero_cokernel' _ (K.homologyIsCokernel i j (by simp [← h]))
      (K.exactAt_iff_isZero_homology j |>.1 hK)
  have h2 : (cyclesSC K i j h).Exact := by
    have h3 : (ShortComplex.mk (K.iCycles i) (K.d i j) (K.iCycles_d i j)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i j (by simp [← h]))
    let φ : cyclesSC K i j h ⟶ ShortComplex.mk (K.iCycles i) (K.d i j) (K.iCycles_d i j) :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := K.iCycles j
        comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
        comm₂₃ := (Category.id_comp _).trans (K.toCycles_i i j).symm }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles j))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h3
  exact { exact := h2, mono_f := inferInstanceAs (Mono (K.iCycles i)), epi_g := h1 }

omit [Abelian D] in
/-- **Acyclic complexes in the derived category.** The image of a cochain complex of an abelian
category in the derived category is a zero object if and only if the complex is acyclic. -/
lemma _root_.MathlibExt.RightDerivedKInjective.isZero_Q_obj_iff [HasDerivedCategory C]
    (K : CochainComplex C ℤ) : IsZero (DerivedCategory.Q.obj K) ↔ K.Acyclic := by
  constructor
  · intro h4 n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso ((DerivedCategory.homologyFunctor C n).map_isZero h4)
      ((DerivedCategory.homologyFunctorFactors C n).symm.app _)
  · intro h4
    have h5 : QuasiIso (0 : K ⟶ (0 : CochainComplex C ℤ)) := by
      refine ⟨fun n => ?_⟩
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact IsZero.isIso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h4 n))
        ((HomologicalComplex.homologyFunctor C _ n).map_isZero (isZero_zero _)) _
    have h6 : IsIso (DerivedCategory.Q.map
      (0 : K ⟶ (0 : CochainComplex C ℤ))) := inferInstance
    exact IsZero.of_iso (DerivedCategory.Q.map_isZero (isZero_zero _))
      (asIso (DerivedCategory.Q.map
        (0 : K ⟶ (0 : CochainComplex C ℤ))))

omit [Abelian D] in
/-- **Quasi-isomorphisms and cones.** A morphism of cochain complexes of an abelian category is a
quasi-isomorphism if and only if its mapping cone is acyclic. -/
lemma _root_.MathlibExt.RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (CochainComplex.mappingCone φ).Acyclic := by
  let _ := HasDerivedCategory.standard C
  have h := DerivedCategory.mappingCone_triangle_distinguished φ
  have h1 := Triangle.isZero₃_iff_isIso₁ _ h
  have h3 := isZero_Q_obj_iff (CochainComplex.mappingCone φ)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso C φ).symm.trans (h1.symm.trans h3)

variable (hF : IsAdapted G F)
include hF

omit [Abelian D] [G.Additive] [PreservesFiniteLimits G] [F.IsClosedUnderIsomorphisms] in
lemma prop_cycles {K : CochainComplex C ℤ} (hK : K.Acyclic) (m : ℤ) [K.IsStrictlyGE m]
    (h : ∀ i, F (K.X i)) (i : ℤ) : F (K.cycles i) := by
  have h0 : ∀ i < m, F (K.cycles i) := fun i hi => by
    refine hF.zero _ ?_
    have : IsZero (K.X i) := K.isZero_of_isStrictlyGE m i hi
    exact IsZero.of_mono (K.iCycles i) this
  by_cases hi : i < m
  · exact h0 i hi
  · obtain ⟨n, rfl⟩ := Int.le.dest (show m - 1 ≤ i by omega)
    clear hi
    induction n with
    | zero => exact h0 _ (by simp)
    | succ n ih =>
      exact hF.quot _ (cyclesSC_shortExact K (m - 1 + n) (m - 1 + (n + 1 : ℕ)) (by push_cast; ring)
        (hK _)) ih (h _)

omit [F.IsClosedUnderIsomorphisms] in
lemma acyclic_map {K : CochainComplex C ℤ} (hK : K.Acyclic) (m : ℤ) [K.IsStrictlyGE m]
    (h : ∀ i, F (K.X i)) : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  intro i
  have h1 := cyclesSC_shortExact K (i - 1) i (by ring) (hK i)
  have h2 : Epi (G.map (K.toCycles (i - 1) i)) := hF.epi _ h1 (hF.prop_cycles hK m h _)
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  have h3 : (ShortComplex.mk (G.map (K.iCycles i)) (G.map (K.d i (i + 1)))
      (by rw [← G.map_comp, K.iCycles_d, G.map_zero])).Exact := by
    have h4 : (ShortComplex.mk (K.iCycles i) (K.d i (i + 1)) (K.iCycles_d i (i + 1))).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i (i + 1) (by simp))
    exact h4.map_of_mono_of_preservesKernel G (inferInstanceAs (Mono (K.iCycles i))) inferInstance
  let φ : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).sc' (i - 1) i (i + 1) ⟶
      (ShortComplex.mk (G.map (K.iCycles i)) (G.map (K.d i (i + 1)))
      (by rw [← G.map_comp, K.iCycles_d, G.map_zero])) :=
    { τ₁ := G.map (K.toCycles (i - 1) i)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [← G.map_comp]
      comm₂₃ := by simp }
  have : Epi φ.τ₁ := h2
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h3

lemma quasiIso_map {K L : CochainComplex C ℤ} (φ : K ⟶ L) [QuasiIso φ] (m : ℤ)
    [K.IsStrictlyGE m] [L.IsStrictlyGE m] (hK : ∀ i, F (K.X i)) (hL : ∀ i, F (L.X i)) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  have h1 : (CochainComplex.mappingCone φ).Acyclic :=
    (quasiIso_iff_acyclic_mappingCone φ).1 inferInstance
  have e : ∀ i, (CochainComplex.mappingCone φ).X i ≅ K.X (i + 1) ⊞ L.X i := fun i =>
    HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) (by simp)
  have h2 : (CochainComplex.mappingCone φ).IsStrictlyGE (m - 1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    refine IsZero.of_iso ?_ (e i)
    rw [biprod_isZero_iff]
    exact ⟨K.isZero_of_isStrictlyGE m _ (by omega), L.isZero_of_isStrictlyGE m _ (by omega)⟩
  have h3 : ∀ i, F ((CochainComplex.mappingCone φ).X i) := fun i =>
    F.prop_of_iso (e i).symm (hF.biprod _ _ (hK _) (hL _))
  have h4 := hF.acyclic_map h1 (m - 1) h3
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun i => (h4 i).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ G)

end IsAdapted

variable [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (G : C ⥤ D) [G.Additive] {RG : DerivedCategory C ⥤ DerivedCategory D}
  (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RG)
  [RG.IsRightDerivedFunctor α (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]

/-- **Adapted objects compute right derived functors.** Let `G` be an additive left exact functor
from a Grothendieck abelian category to an abelian category, `RG` a right derived functor of `G` on
unbounded derived categories, with unit `α`, and `F` a class of objects that is closed under
isomorphisms, adapted to `G` (`IsAdapted`) and contains the injective objects. If the terms of a
cochain complex `K` lie in `F` and vanish below some degree, then `α` is an isomorphism at `K`. -/
lemma isIso_unit_of_adapted [PreservesFiniteLimits G] {F : ObjectProperty C}
    [F.IsClosedUnderIsomorphisms] (hF : IsAdapted G F)
    (hinj : ∀ I : C, Injective I → F I) (K : CochainComplex C ℤ) (m : ℤ) [K.IsStrictlyGE m]
    (hK : ∀ i, F (K.X i)) : IsIso (α.app K) := by
  have : EnoughInjectives C := inferInstance
  obtain ⟨J, j, _, hJ, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K m
  have h1 : J.IsKInjective := CochainComplex.isKInjective_of_injective J m
  have h2 := isIso_unit G α J
  have h3 := hF.quasiIso_map j m hK (fun i => hinj _ (hJ i))
  have h4 := α.naturality j
  have h5 : IsIso ((G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map j) :=
    (inferInstance : IsIso (DerivedCategory.Q.map
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map j)))
  have h6 : IsIso ((DerivedCategory.Q ⋙ RG).map j) :=
    (inferInstance : IsIso (RG.map (DerivedCategory.Q.map j)))
  have h7 : IsIso (α.app K ≫ (DerivedCategory.Q ⋙ RG).map j) := by rw [← h4]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((DerivedCategory.Q ⋙ RG).map j)

end MathlibExt.RightDerivedKInjective
