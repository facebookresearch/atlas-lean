/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowModelFunctor
public import MathlibExt.Algebra.Homology.SplitCycleRowAdditiveCoefficientTransport
public import MathlibExt.Algebra.Homology.SplitCycleRowKProjective
public import MathlibExt.Algebra.Homology.SplitCycleRowWeakEquivalences
public import MathlibExt.Algebra.Homology.CanonicalSplitCycleRows
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic
public import Lean.Elab.Tactic.Omega

/-!
# An unbounded integer split-cycle-row example

Each term is the biproduct (ℤ ⊞ ℤ) ⊞ ℤ. The differential projects onto the outgoing integer
summand and includes it into the next boundary summand. It is nonzero and squares to zero; the
middle integer summand represents nonzero homology. The complex is K-projective, and its
opposite cochain realization is K-injective.

Doubling is neither null-homotopic nor a quasi-isomorphism. Tensoring on the left by ZMod two
kills the double map and takes the integer doubling monomorphism to a nonmonomorphism on a
nonzero tensor object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IntegerSplitCycleRowModels

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  HomologicalComplex.SplitCycleRows Opposite
open scoped TensorProduct

/-- The rank-one integer module is the boundary and homology summand.

Source: derived here. -/
abbrev B : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The cycles object is the biproduct of the boundary and homology summands.

Source: derived here. -/
abbrev Z : ModuleCat ℤ := B ⊞ B

/-- Each complex term is the biproduct of the cycles object and the outgoing boundary summand.

Source: derived here. -/
abbrev X : ModuleCat ℤ := Z ⊞ B

/-- The differential projects to the outgoing boundary and includes it in the next boundary summand.

Source: derived here. -/
def differential : X ⟶ X :=
  (biprod.snd : X ⟶ B) ≫ (biprod.inl : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)

/-- The displayed differential squares to zero.

Source: derived here. -/
lemma differential_square_zero : differential ≫ differential = 0 := by
  simp only [differential, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp]

/-- The unbounded integer cochain complex has the displayed term and differential at every successor
degree.

Source: derived here. -/
def complex : CochainComplex (ModuleCat ℤ) ℤ where
  X _ := X
  d i j := if i + 1 = j then differential else 0
  shape i j h := by
    change ¬ (i + 1 = j) at h
    exact if_neg h
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    simp only [if_pos hij, if_pos hjk, differential_square_zero]

/-- The successor differential is the displayed biproduct map.

Source: derived here. -/
lemma complex_d_successor (i : ℤ) : complex.d i (i + 1) = differential :=
  if_pos rfl

/-- Addition by one is the neighbour permutation of the integer cochain shape.

Source: derived here. -/
def successor : ℤ ≃ ℤ := Equiv.ofBijective (fun i : ℤ => i + 1) ⟨
  (by intro i j h; exact add_right_cancel h),
  (by intro j; exact ⟨j - 1, sub_add_cancel j 1⟩)⟩

/-- The two biproduct splittings give split-cycle rows for the integer complex.

Source: derived here. -/
def row : SplitCycleRows complex successor where
  B _ := B
  Z _ := Z
  H _ := B
  b _ := biprod.inl
  p _ := biprod.snd
  z _ := biprod.inl
  d _ := biprod.snd
  bp _ := biprod.inl_snd
  zd _ := biprod.inl_snd
  splitting₁ _ := ShortComplex.Splitting.ofHasBinaryBiproduct B B
  splitting₂ _ := ShortComplex.Splitting.ofHasBinaryBiproduct Z B
  differential_eq i := by
    change (if i + 1 = i + 1 then differential else 0) = differential
    exact if_pos rfl
  rel_iff _ _ := Iff.rfl

/-- The chosen boundary primitive is one in the outgoing boundary summand.

Source: derived here. -/
def boundaryPrimitive : X := (biprod.inr : B ⟶ X) (1 : ℤ)

/-- The differential of the chosen primitive has incoming boundary coordinate one.

Source: derived here. -/
lemma differential_boundaryPrimitive_read :
    (biprod.fst : Z ⟶ B)
      ((biprod.fst : X ⟶ Z) (differential boundaryPrimitive)) = (1 : ℤ) := by
  have h : (biprod.inr : B ⟶ X) ≫ differential ≫
      (biprod.fst : X ⟶ Z) ≫ (biprod.fst : Z ⟶ B) = 𝟙 B := by
    simp only [differential, Category.assoc, biprod.inr_snd_assoc,
      biprod.inl_fst_assoc, biprod.inl_fst]
  have h₁ := congrArg (fun f : B ⟶ B => f (1 : ℤ)) h
  simpa only [boundaryPrimitive, ModuleCat.comp_apply, ModuleCat.id_apply] using h₁

/-- The displayed differential is nonzero.

Source: derived here. -/
lemma differential_ne_zero : differential ≠ 0 := by
  intro h
  have hh := differential_boundaryPrimitive_read
  rw [h] at hh
  change (biprod.fst : Z ⟶ B).hom
    ((biprod.fst : X ⟶ Z).hom ((0 : X ⟶ X).hom boundaryPrimitive)) = 1 at hh
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

/-- The chosen outgoing boundary primitive is nonzero.

Source: derived here. -/
lemma boundaryPrimitive_ne_zero : boundaryPrimitive ≠ 0 := by
  intro h
  have hh := differential_boundaryPrimitive_read
  rw [h] at hh
  change (biprod.fst : Z ⟶ B).hom
    ((biprod.fst : X ⟶ Z).hom (differential.hom 0)) = 1 at hh
  simp only [map_zero] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

/-- Every term of the unbounded integer complex is nonzero.

Source: derived here. -/
lemma complex_X_not_isZero (i : ℤ) : ¬ IsZero (complex.X i) := by
  intro h
  have hh := congrArg (fun f : X ⟶ X => f boundaryPrimitive)
    (h.eq_of_src (𝟙 (complex.X i)) 0)
  change boundaryPrimitive = (0 : X ⟶ X).hom boundaryPrimitive at hh
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hh
  exact boundaryPrimitive_ne_zero hh

/-- One in the homology summand gives the chosen cycle representative.

Source: derived here. -/
def homologyOne : X :=
  ((biprod.inr : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)) (1 : ℤ)

/-- The differential kills the chosen homology representative.

Source: derived here. -/
lemma differential_homologyOne : differential homologyOne = 0 := by
  have h : ((biprod.inr : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)) ≫ differential = 0 := by
    simp only [differential, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp]
  have hh := congrArg (fun f : B ⟶ X => f (1 : ℤ)) h
  simpa only [homologyOne, ModuleCat.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hh

/-- The homology projection reads the chosen homology representative as one.

Source: derived here. -/
lemma homologyProjection_homologyOne : row.homologyProjection.f 0 homologyOne = (1 : ℤ) := by
  have h : ((biprod.inr : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)) ≫
      (biprod.fst : X ⟶ Z) ≫ (biprod.snd : Z ⟶ B) = 𝟙 B := by
    simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd]
  have hh := congrArg (fun f : B ⟶ B => f (1 : ℤ)) h
  change ((biprod.fst : X ⟶ Z) ≫ (biprod.snd : Z ⟶ B)) homologyOne = 1
  simpa only [homologyOne, ModuleCat.comp_apply, ModuleCat.id_apply] using hh

/-- The differential followed by the homology projection is zero.

Source: derived here. -/
lemma differential_comp_homologyProjection : differential ≫ row.homologyProjection.f 0 = 0 := by
  change differential ≫ (biprod.fst : X ⟶ Z) ≫ (biprod.snd : Z ⟶ B) = 0
  simp only [differential, Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd, comp_zero]

/-- The chosen homology representative is not the differential of any term element.

Source: derived here. -/
lemma differential_ne_homologyOne (x : X) : differential x ≠ homologyOne := by
  intro h
  have hh := congrArg (fun y : X => row.homologyProjection.f 0 y) h
  have hz := congrArg (fun f : X ⟶ B => f x) differential_comp_homologyProjection
  have hz' : row.homologyProjection.f 0 (differential x) = 0 := by
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hz
  rw [hz', homologyProjection_homologyOne] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

/-- The row homotopy returns a primitive for the chosen boundary.

Source: derived here. -/
def returnedPrimitive : X :=
  row.homotopyIdProjectionSection.hom 0 (-1) (differential boundaryPrimitive)

/-- The differential of the returned primitive is the chosen boundary.

Source: derived here. -/
lemma differential_returnedPrimitive :
    differential returnedPrimitive = differential boundaryPrimitive := by
  have h := row.homotopyIdProjectionSection.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from by decide),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from by decide)] at h
  change 𝟙 X = differential ≫ row.homotopyIdProjectionSection.hom 1 0 +
    row.homotopyIdProjectionSection.hom 0 (-1) ≫ differential +
      row.homologyProjection.f 0 ≫ row.homologySection.f 0 at h
  have hp := congrArg (fun f : X ⟶ X => differential ≫ f) h
  simp only [Preadditive.comp_add, Category.comp_id, Category.assoc] at hp
  rw [← Category.assoc differential differential _, differential_square_zero,
    zero_comp, ← Category.assoc differential (row.homologyProjection.f 0) _,
    differential_comp_homologyProjection, zero_comp] at hp
  simp only [zero_add, add_zero] at hp
  have he := congrArg (fun f : X ⟶ X => f boundaryPrimitive) hp
  simpa only [returnedPrimitive, ModuleCat.comp_apply] using he.symm

/-- The unbounded integer complex is K-projective.

Source: derived here. -/
lemma complex_isKProjective : complex.IsKProjective := by
  let M := ((zeroDifferentialFunctor (ComplexShape.up ℤ)).obj row.H)
  letI : ∀ i, Projective (M.X i) := fun _ => by change Projective B; infer_instance
  letI : M.IsKProjective :=
    CochainComplex.isKProjective_of_projective_of_zeroDifferentials M (fun _ _ => rfl)
  exact row.homotopyEquiv.symm.isKProjective

/-- The opposite integer-cochain realization is K-injective.

Source: derived here. -/
lemma complex_op_isKInjective :
    ((CochainComplex.opEquivalence (ModuleCat ℤ)).functor.obj (op complex)).IsKInjective := by
  let M := ((zeroDifferentialFunctor (ComplexShape.up ℤ)).obj row.H)
  let N := (CochainComplex.opEquivalence (ModuleCat ℤ)).functor.obj (op M)
  letI : ∀ i, Injective (N.X i) := fun _ => by change Injective (op B); infer_instance
  letI : N.IsKInjective := CochainComplex.isKInjective_of_injective_of_zeroDifferentials N
    (by intro i j; change (0 : B ⟶ B).op = 0; exact CategoryTheory.Limits.op_zero _ _)
  exact row.homotopyEquiv.opCochain.isKInjective

/-- The complex endomorphism is the sum of two identities.

Source: derived here. -/
def doubleMap : complex ⟶ complex := 𝟙 complex + 𝟙 complex

/-- The model readout of the double map is twice the model identity.

Source: derived here. -/
lemma modelMap_doubleMap : row.modelMap row doubleMap =
    𝟙 (((zeroDifferentialFunctor (ComplexShape.up ℤ)).obj row.H)) + 𝟙 _ := by
  rw [doubleMap, row.modelMap_add, row.modelMap_id]

/-- The double map is not null-homotopic.

Source: derived here. -/
lemma doubleMap_not_nullHomotopic : ¬ Nonempty (Homotopy doubleMap 0) := by
  intro h
  have hm := (row.modelMap_eq_zero_iff_nonempty_homotopy_zero row doubleMap).mpr h
  rw [modelMap_doubleMap] at hm
  have hh := congrArg (fun f => f.f 0 (1 : ℤ)) hm
  change (2 : ℤ) = 0 at hh
  exact (by decide : (2 : ℤ) ≠ 0) hh

/-- The integer summand endomorphism is the sum of two identities.

Source: derived here. -/
def doubleB : B ⟶ B := 𝟙 B + 𝟙 B

/-- Doubling on the rank-one integer module is a monomorphism.

Source: derived here. -/
lemma doubleB_mono : Mono doubleB :=
  (ModuleCat.mono_iff_injective doubleB).mpr (by
    intro x y h
    change x + x = y + y at h
    omega)

/-- Doubling on the rank-one integer module is not an epimorphism.

Source: derived here. -/
lemma doubleB_not_epi : ¬ Epi doubleB := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective doubleB).mp h (1 : ℤ)
  change x + x = 1 at hx
  omega

/-- The double complex map is not a quasi-isomorphism.

Source: derived here. -/
lemma doubleMap_not_quasiIso : ¬ QuasiIso doubleMap := by
  intro h
  letI : QuasiIso doubleMap := h
  letI : QuasiIso row.homologySection := row.quasiIso_homologySection
  letI : QuasiIso row.homologyProjection := row.quasiIso_homologyProjection
  let m := row.modelMap row doubleMap
  letI : QuasiIso m := by dsimp [m, modelMap]; infer_instance
  letI : IsIso m := HomologicalComplex.isIso_of_quasiIso_of_zeroDifferentials m
    (fun _ _ => rfl) (fun _ _ => rfl)
  letI : IsIso (m.f 0) := by
    change IsIso ((HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.up ℤ) 0).map m)
    infer_instance
  have hm : Epi (m.f 0) := inferInstance
  dsimp only [m] at hm
  rw [modelMap_doubleMap] at hm
  exact doubleB_not_epi hm

/-- The coefficient module is the integer module ZMod two.

Source: derived here. -/
abbrev modTwo : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- Tensoring on the left by ZMod two is the additive coefficient functor.

Source: derived here. -/
def tensorModTwo : ModuleCat ℤ ⥤ ModuleCat ℤ := MonoidalCategory.tensorLeft modTwo

/-- Every element of the tensor coefficient image has double zero.

Source: derived here. -/
lemma tensorModTwo_double_zero (A : ModuleCat ℤ) (x : tensorModTwo.obj A) : x + x = 0 := by
  change (x : ZMod 2 ⊗[ℤ] A) + x = 0
  induction x using TensorProduct.inductionOn with
  | tmul n a =>
      have hn : n + n = 0 := by
        have htwo : (2 : ZMod 2) = 0 := by decide
        rw [← two_mul, htwo, zero_mul]
      rw [← TensorProduct.add_tmul, hn, TensorProduct.zero_tmul]
  | add x y hx hy =>
      rw [add_add_add_comm, hx, hy, zero_add]

/-- The tensor element one tensor one is nonzero.

Source: derived here. -/
lemma tensorModTwo_one_tmul_one_ne_zero :
    ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) : tensorModTwo.obj B) ≠ 0 := by
  intro h
  have hh := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  have he : (1 : ZMod 2) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hh
  exact (by decide : (1 : ZMod 2) ≠ 0) he

/-- The coefficient image of the integer doubling map is zero.

Source: derived here. -/
lemma tensorModTwo_map_doubleB : tensorModTwo.map doubleB = 0 := by
  rw [doubleB, tensorModTwo.map_add, tensorModTwo.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  exact tensorModTwo_double_zero B x

/-- The coefficient image of the integer doubling monomorphism is not monic.

Source: derived here. -/
lemma tensorModTwo_map_doubleB_not_mono : ¬ Mono (tensorModTwo.map doubleB) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (tensorModTwo.map doubleB)).mp h
  have he : tensorModTwo.map doubleB ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) =
      tensorModTwo.map doubleB 0 := by rw [tensorModTwo_map_doubleB]; rfl
  exact tensorModTwo_one_tmul_one_ne_zero (hi he)

/-- The coefficient image of the double complex map is zero.

Source: derived here. -/
lemma tensorModTwo_map_doubleMap :
    (tensorModTwo.mapHomologicalComplex (ComplexShape.up ℤ)).map doubleMap = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  change tensorModTwo.map (𝟙 X + 𝟙 X) = 0
  rw [tensorModTwo.map_add, tensorModTwo.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  exact tensorModTwo_double_zero X x

/-- The coefficient image of the double complex map has zero model readout.

Source: derived here. -/
lemma tensorModTwo_modelMap_doubleMap :
    (row.mapCoefficient tensorModTwo).modelMap (row.mapCoefficient tensorModTwo)
      ((tensorModTwo.mapHomologicalComplex (ComplexShape.up ℤ)).map doubleMap) = 0 := by
  rw [tensorModTwo_map_doubleMap, modelMap_zero]

/-- The coefficient image of the double map is null-homotopic.

Source: derived here. -/
def tensorModTwo_doubleMap_homotopyZero :
    Homotopy ((tensorModTwo.mapHomologicalComplex (ComplexShape.up ℤ)).map doubleMap) 0 :=
  (row.mapCoefficient tensorModTwo).homotopyOfModelMapEq (row.mapCoefficient tensorModTwo)
    (by rw [tensorModTwo_modelMap_doubleMap, modelMap_zero])

/-- The actual zero-differential integer model used by the original row has native canonical rows.

Source: derived here. -/
abbrev canonicalIntegerModel : CochainComplex (ModuleCat ℤ) ℤ :=
  (zeroDifferentialFunctor (ComplexShape.up ℤ)).obj row.H

/-- Native homology of the actual integer model is projective through its zero-data chart.

Source: derived here. -/
lemma canonicalIntegerModel_homology_projective (i : ℤ) :
    Projective (canonicalIntegerModel.homology i) :=
  Projective.of_iso (zeroDifferentialHomologyIso canonicalIntegerModel i
    (fun _ _ => rfl)).symm (by change Projective B; infer_instance)

/-- The actual native boundary kernel of the zero-differential integer model is zero.

Source: derived here. -/
lemma canonicalIntegerModel_boundaries_isZero (i : ℤ) :
    IsZero (kernel (canonicalIntegerModel.homologyπ i)) := by
  letI : IsIso (canonicalIntegerModel.homologyπ i) :=
    HomologicalComplex.ZeroDifferential.isIso_projection
      (fun j k => (rfl : canonicalIntegerModel.d j k = 0)) i
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι (canonicalIntegerModel.homologyπ i))).1
  rw [Category.id_comp, zero_comp]
  apply (cancel_mono (canonicalIntegerModel.homologyπ i)).1
  rw [kernel.condition, zero_comp]

/-- The existing native canonical constructor applies with actual integer homology and boundaries.

Source: derived here. -/
def canonicalIntegerRows : SplitCycleRows canonicalIntegerModel successor :=
  canonicalIntegerModel.canonicalSplitCycleRows successor (fun _ _ => Iff.rfl)
    canonicalIntegerModel_homology_projective
    (fun i => (canonicalIntegerModel_boundaries_isZero i).projective)

/-- The actual canonical integer rows construct their positive native homotopy model.

Source: derived here. -/
example : QuasiIso canonicalIntegerRows.homologyProjection :=
  canonicalIntegerRows.quasiIso_homologyProjection

/-- The positive inverse constructor retains the original identity on the unbounded integer row.

Source: derived here. -/
example : (row.homotopyEquivOfQuasiIso row (𝟙 complex)).hom = 𝟙 complex :=
  row.homotopyEquivOfQuasiIso_hom row (𝟙 complex)

/-- The actual returned inverse of the identity acts as the identity on native homology.

Source: derived here. -/
example (i : ℤ) :
    homologyMap (row.homotopyEquivOfQuasiIso row (𝟙 complex)).inv i =
      𝟙 (complex.homology i) := by
  let E := row.homotopyEquivOfQuasiIso row (𝟙 complex)
  have h := (E.toHomologyIso i).hom_inv_id
  change homologyMap E.hom i ≫ homologyMap E.inv i = 𝟙 (complex.homology i) at h
  rw [row.homotopyEquivOfQuasiIso_hom, homologyMap_id, Category.id_comp] at h
  exact h

/-- A genuine constant diagram on the parallel-pair category uses the original integer complex.

Source: derived here. -/
def constantIntegerDiagram : WalkingParallelPair ⥤ CochainComplex (ModuleCat ℤ) ℤ :=
  (Functor.const WalkingParallelPair).obj complex

/-- The constant-diagram comparison evaluates to the original native homology projection.

Source: derived here. -/
example (j : WalkingParallelPair) :
    (quotientModelNatIso constantIntegerDiagram (fun _ => successor) (fun _ => row)).hom.app j =
      (HomotopyCategory.quotient (ModuleCat ℤ) (ComplexShape.up ℤ)).map
        row.homologyProjection :=
  quotientModelNatIso_hom_app constantIntegerDiagram (fun _ => successor) (fun _ => row) j

/-- The inverse constant-diagram comparison evaluates to the original native homology section.

Source: derived here. -/
example (j : WalkingParallelPair) :
    (quotientModelNatIso constantIntegerDiagram (fun _ => successor) (fun _ => row)).inv.app j =
      (HomotopyCategory.quotient (ModuleCat ℤ) (ComplexShape.up ℤ)).map row.homologySection :=
  quotientModelNatIso_inv_app constantIntegerDiagram (fun _ => successor) (fun _ => row) j

/-- Both actual parallel arrows satisfy the constructed constant-diagram comparison square.

Source: derived here. -/
example (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :
    (constantIntegerDiagram ⋙ HomotopyCategory.quotient (ModuleCat ℤ) (ComplexShape.up ℤ)).map f ≫
      (quotientModelNatIso constantIntegerDiagram (fun _ => successor) (fun _ => row)).hom.app
        WalkingParallelPair.one =
      (quotientModelNatIso constantIntegerDiagram (fun _ => successor) (fun _ => row)).hom.app
        WalkingParallelPair.zero ≫
        (modelFunctor constantIntegerDiagram (fun _ => successor) (fun _ => row) ⋙
          HomotopyCategory.quotient (ModuleCat ℤ) (ComplexShape.up ℤ)).map f :=
  (quotientModelNatIso constantIntegerDiagram (fun _ => successor) (fun _ => row)).hom.naturality f

end IntegerSplitCycleRowModels
