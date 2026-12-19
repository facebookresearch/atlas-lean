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
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Data.ZMod.Basic
public import Lean.Elab.Tactic.Omega

/-!
# A nonzero unbounded integer split row and coefficient loss

Every term is the native biproduct (ℤ ⊞ ℤ) ⊞ ℤ. The differential
projects to the last ℤ and includes it into the boundary summand at the
next degree. It is nonzero and squares to zero. The middle ℤ represents
nonzero homology, and the native split-row homotopy returns a primitive
of an explicit nonzero boundary. The actual complex is K-projective.

The map id+id is not null-homotopic or a quasi-isomorphism. The additive
coefficient functor (ℤ/2)⊗ℤ− kills that original map. It also takes an
actual monomorphism ℤ→ℤ to a nonmonomorphism on a nonzero tensor object.
No exactness or expected coefficient isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IntegerSplitCycleRowModels

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  HomologicalComplex.SplitCycleRows Opposite
open scoped TensorProduct

/-- The actual regular integer module B is both the boundary and homology
summand of the split row below. Its projectivity is the native free-module
projectivity, not an extra property of the complex. -/
abbrev B : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The original cycles object is the native biproduct of boundary B and
homology B. Its maps are the native biproduct maps in ModuleCat ℤ. -/
abbrev Z : ModuleCat ℤ := B ⊞ B

/-- Every original complex term is the native biproduct Z ⊞ B, where the
last summand maps to the boundary at the next original integer degree. -/
abbrev X : ModuleCat ℤ := Z ⊞ B

/-- The original nonzero differential on X projects to the last B,
includes that B into the boundary of Z, then includes Z into the next X. -/
def differential : X ⟶ X :=
  (biprod.snd : X ⟶ B) ≫ (biprod.inl : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)

/-- The actual differential squares to zero because the cycles inclusion
followed by the outgoing boundary projection is zero in the native biproduct. -/
lemma differential_square_zero : differential ≫ differential = 0 := by
  simp only [differential, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp]

/-- The original integer cochain complex has X in every degree and the
displayed nonzero differential exactly at i→i+1. Every other differential
is zero, and its chain equation is earned from differential_square_zero. -/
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

/-- For the original integer complex and i : ℤ, its actual adjacent
differential is precisely the displayed native biproduct map. -/
lemma complex_d_successor (i : ℤ) : complex.d i (i + 1) = differential :=
  if_pos rfl

/-- The actual neighbour permutation for integer cochains is i↦i+1.
Native Equiv.ofBijective uses the actual cancellation and predecessor
witness, leaving the original integer indexing intact. -/
def successor : ℤ ≃ ℤ := Equiv.ofBijective (fun i : ℤ => i + 1) ⟨
  (by intro i j h; exact add_right_cancel h),
  (by intro j; exact ⟨j - 1, sub_add_cancel j 1⟩)⟩

/-- The original complex has actual split-cycle rows B→Z→B and Z→X→B.
Both splittings are the native ofHasBinaryBiproduct structures. The original
differential is the displayed projection-inclusion-inclusion composite. -/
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

/-- The actual boundary primitive is one in the outgoing B-summand of X,
using the native biproduct inclusion. It is an element of the original term. -/
def boundaryPrimitive : X := (biprod.inr : B ⟶ X) (1 : ℤ)

/-- Applying the original differential to boundaryPrimitive and reading
the incoming boundary coordinate gives one in B. This is a nonzero actual
boundary, with both native projections and the original map retained. -/
lemma differential_boundaryPrimitive_read :
    (biprod.fst : Z ⟶ B)
      ((biprod.fst : X ⟶ Z) (differential boundaryPrimitive)) = (1 : ℤ) := by
  have h : (biprod.inr : B ⟶ X) ≫ differential ≫
      (biprod.fst : X ⟶ Z) ≫ (biprod.fst : Z ⟶ B) = 𝟙 B := by
    simp only [differential, Category.assoc, biprod.inr_snd_assoc,
      biprod.inl_fst_assoc, biprod.inl_fst]
  have h₁ := congrArg (fun f : B ⟶ B => f (1 : ℤ)) h
  simpa only [boundaryPrimitive, ModuleCat.comp_apply, ModuleCat.id_apply] using h₁

/-- The original differential is not zero: the outgoing primitive has
incoming boundary coordinate one under this exact differential. -/
lemma differential_ne_zero : differential ≠ 0 := by
  intro h
  have hh := differential_boundaryPrimitive_read
  rw [h] at hh
  change (biprod.fst : Z ⟶ B).hom
    ((biprod.fst : X ⟶ Z).hom ((0 : X ⟶ X).hom boundaryPrimitive)) = 1 at hh
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

/-- The same actual boundary primitive is nonzero in X. Otherwise the
original differential and both projections would read zero instead of one. -/
lemma boundaryPrimitive_ne_zero : boundaryPrimitive ≠ 0 := by
  intro h
  have hh := differential_boundaryPrimitive_read
  rw [h] at hh
  change (biprod.fst : Z ⟶ B).hom
    ((biprod.fst : X ⟶ Z).hom (differential.hom 0)) = 1 at hh
  simp only [map_zero] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

/-- Every actual integer term of the original complex is nonzero, because
it contains boundaryPrimitive. This statement preserves the original
unrestricted degree rather than imposing a support bound. -/
lemma complex_X_not_isZero (i : ℤ) : ¬ IsZero (complex.X i) := by
  intro h
  have hh := congrArg (fun f : X ⟶ X => f boundaryPrimitive)
    (h.eq_of_src (𝟙 (complex.X i)) 0)
  change boundaryPrimitive = (0 : X ⟶ X).hom boundaryPrimitive at hh
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hh
  exact boundaryPrimitive_ne_zero hh

/-- The actual homology representative is one in the homology B-summand
of Z and then in the cycles summand of X, using both native inclusions. -/
def homologyOne : X :=
  ((biprod.inr : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)) (1 : ℤ)

/-- The original differential kills the actual homology representative,
because its cycles inclusion is killed by the outgoing projection. -/
lemma differential_homologyOne : differential homologyOne = 0 := by
  have h : ((biprod.inr : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)) ≫ differential = 0 := by
    simp only [differential, Category.assoc, biprod.inl_snd_assoc, comp_zero, zero_comp]
  have hh := congrArg (fun f : B ⟶ X => f (1 : ℤ)) h
  simpa only [homologyOne, ModuleCat.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hh

/-- The actual row-model projection reads homologyOne as one in the
original homology B, distinguishing this cycle from every boundary. -/
lemma homologyProjection_homologyOne : row.homologyProjection.f 0 homologyOne = (1 : ℤ) := by
  have h : ((biprod.inr : B ⟶ Z) ≫ (biprod.inl : Z ⟶ X)) ≫
      (biprod.fst : X ⟶ Z) ≫ (biprod.snd : Z ⟶ B) = 𝟙 B := by
    simp only [Category.assoc, biprod.inl_fst_assoc, biprod.inr_snd]
  have hh := congrArg (fun f : B ⟶ B => f (1 : ℤ)) h
  change ((biprod.fst : X ⟶ Z) ≫ (biprod.snd : Z ⟶ B)) homologyOne = 1
  simpa only [homologyOne, ModuleCat.comp_apply, ModuleCat.id_apply] using hh

/-- The original differential followed by the actual row-model projection
is zero. Both maps are the native split-row maps in this same original X. -/
lemma differential_comp_homologyProjection : differential ≫ row.homologyProjection.f 0 = 0 := by
  change differential ≫ (biprod.fst : X ⟶ Z) ≫ (biprod.snd : Z ⟶ B) = 0
  simp only [differential, Category.assoc, biprod.inl_fst_assoc, biprod.inl_snd, comp_zero]

/-- For every original x : X, differential(x) differs from homologyOne.
The actual model projection reads a boundary as zero and the chosen cycle
as one; no abstract nonboundary witness is assumed. -/
lemma differential_ne_homologyOne (x : X) : differential x ≠ homologyOne := by
  intro h
  have hh := congrArg (fun y : X => row.homologyProjection.f 0 y) h
  have hz := congrArg (fun f : X ⟶ B => f x) differential_comp_homologyProjection
  have hz' : row.homologyProjection.f 0 (differential x) = 0 := by
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hz
  rw [hz', homologyProjection_homologyOne] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

/-- The actual native row homotopy supplies a primitive for the explicit
nonzero boundary at degree zero: apply its predecessor component to the
original boundary differential(boundaryPrimitive). -/
def returnedPrimitive : X :=
  row.homotopyIdProjectionSection.hom 0 (-1) (differential boundaryPrimitive)

/-- The returned native homotopy primitive has exactly the original
boundary as its differential. This follows from the actual homotopy comm
equation, differential²=0 and the original projection's zero boundary value. -/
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

/-- The original unbounded integer complex is natively K-projective.
Its actual row model has projective regular-module terms and zero
differentials, and the proved original homotopy equivalence transports
the native criterion. Term-projectivity alone is not used as a criterion. -/
lemma complex_isKProjective : complex.IsKProjective := by
  let M := zeroDifferentialModel row.H (ComplexShape.up ℤ)
  letI : ∀ i, Projective (M.X i) := fun _ => by change Projective B; infer_instance
  letI : M.IsKProjective :=
    CochainComplex.isKProjective_of_projective_of_zeroDifferentials M (fun _ _ => rfl)
  exact row.homotopyEquiv.symm.isKProjective

/-- The actual opposite integer-cochain realization is K-injective.
Its model terms are the native injective opposites of the projective
regular modules, and its homotopy equivalence is transported natively. -/
lemma complex_op_isKInjective :
    ((CochainComplex.opEquivalence (ModuleCat ℤ)).functor.obj (op complex)).IsKInjective := by
  let M := zeroDifferentialModel row.H (ComplexShape.up ℤ)
  let N := (CochainComplex.opEquivalence (ModuleCat ℤ)).functor.obj (op M)
  letI : ∀ i, Injective (N.X i) := fun _ => by change Injective (op B); infer_instance
  letI : N.IsKInjective := CochainComplex.isKInjective_of_injective_of_zeroDifferentials N
    (by intro i j; change (0 : B ⟶ B).op = 0; exact CategoryTheory.Limits.op_zero _ _)
  exact row.homotopyEquiv.opCochain.isKInjective

/-- The original self-map doubleMap is id_complex + id_complex. It is an
actual chain map of the nonzero original integer complex. -/
def doubleMap : complex ⟶ complex := 𝟙 complex + 𝟙 complex

/-- The actual row-model readout of doubleMap is the sum of the two
original model identities, using the proved additive and identity laws. -/
lemma modelMap_doubleMap : row.modelMap row doubleMap =
    𝟙 (zeroDifferentialModel row.H (ComplexShape.up ℤ)) + 𝟙 _ := by
  rw [doubleMap, row.modelMap_add, row.modelMap_id]

/-- The original doubleMap is not null-homotopic. Its actual model
component sends one in the regular integer homology module to two. -/
lemma doubleMap_not_nullHomotopic : ¬ Nonempty (Homotopy doubleMap 0) := by
  intro h
  have hm := (row.modelMap_eq_zero_iff_nonempty_homotopy_zero row doubleMap).mpr h
  rw [modelMap_doubleMap] at hm
  have hh := congrArg (fun f => f.f 0 (1 : ℤ)) hm
  change (2 : ℤ) = 0 at hh
  exact (by decide : (2 : ℤ) ≠ 0) hh

/-- The actual doubling map on the regular boundary/homology module is
the sum of its two native identities. -/
def doubleB : B ⟶ B := 𝟙 B + 𝟙 B

/-- The original doubling map B→B is mono: equality x+x=y+y of integers
implies x=y. This is an actual native ModuleCat monomorphism. -/
lemma doubleB_mono : Mono doubleB :=
  (ModuleCat.mono_iff_injective doubleB).mpr (by
    intro x y h
    change x + x = y + y at h
    omega)

/-- The original doubling map B→B is not epi: no integer x satisfies
x+x=1. This is an actual native epimorphism obstruction. -/
lemma doubleB_not_epi : ¬ Epi doubleB := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective doubleB).mp h (1 : ℤ)
  change x + x = 1 at hx
  omega

/-- The original doubleMap is not a quasi-isomorphism. If it were, its
actual model map would be a zero-differential quasi-isomorphism and hence
an isomorphism; its degree-zero component would make doubleB epi. -/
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

/-- The actual coefficient object is the integer module ZMod 2. The
coefficient functor below is its native tensor-left functor. -/
abbrev modTwo : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The original additive coefficient functor is (ZMod 2)⊗ℤ− in the native
ModuleCat monoidal structure. Exactness is not an assumption. -/
def tensorModTwo : ModuleCat ℤ ⥤ ModuleCat ℤ := MonoidalCategory.tensorLeft modTwo

/-- For every actual integer module A, every element of tensorModTwo(A)
has double zero. Native tensor induction has its two tmul/add cases;
the coefficient relation is the literal 2=0 in ZMod 2. -/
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

/-- The actual nonzero tensor element 1⊗1 in tensorModTwo(B) is detected
by the native right-unit linear equivalence, which reads it as 1 in ZMod 2. -/
lemma tensorModTwo_one_tmul_one_ne_zero :
    ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) : tensorModTwo.obj B) ≠ 0 := by
  intro h
  have hh := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  have he : (1 : ZMod 2) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using hh
  exact (by decide : (1 : ZMod 2) ≠ 0) he

/-- The actual coefficient image of the original mono doubleB is zero.
Native additivity maps its two original identities to two identities on
the actual tensor object, whose every element has double zero. -/
lemma tensorModTwo_map_doubleB : tensorModTwo.map doubleB = 0 := by
  rw [doubleB, tensorModTwo.map_add, tensorModTwo.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = 0
  exact tensorModTwo_double_zero B x

/-- The actual coefficient image of the original mono doubleB is not
mono, because it is zero on the nonzero actual tensor element 1⊗1.
This is a concrete nonflat coefficient loss, not an assumed failure. -/
lemma tensorModTwo_map_doubleB_not_mono : ¬ Mono (tensorModTwo.map doubleB) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (tensorModTwo.map doubleB)).mp h
  have he : tensorModTwo.map doubleB ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) =
      tensorModTwo.map doubleB 0 := by rw [tensorModTwo_map_doubleB]; rfl
  exact tensorModTwo_one_tmul_one_ne_zero (hi he)

/-- Applying the original additive coefficient functor to doubleMap gives
the zero actual chain map of the mapped original complex, in every degree. -/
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

/-- The actual coefficient model readout of doubleMap is zero in the
mapped split row. The original readout was nonzero, and no coefficient
faithfulness or expected homology comparison is assumed. -/
lemma tensorModTwo_modelMap_doubleMap :
    (row.mapCoefficient tensorModTwo).modelMap (row.mapCoefficient tensorModTwo)
      ((tensorModTwo.mapHomologicalComplex (ComplexShape.up ℤ)).map doubleMap) = 0 := by
  rw [tensorModTwo_map_doubleMap, modelMap_zero]

/-- The actual mapped doubleMap is null-homotopic, whereas the original
doubleMap is not. The native mapped split row and its model-zero criterion
give the homotopy, preserving the original additive coefficient functor. -/
def tensorModTwo_doubleMap_homotopyZero :
    Homotopy ((tensorModTwo.mapHomologicalComplex (ComplexShape.up ℤ)).map doubleMap) 0 :=
  (row.mapCoefficient tensorModTwo).homotopyOfModelMapEq (row.mapCoefficient tensorModTwo)
    (by rw [tensorModTwo_modelMap_doubleMap, modelMap_zero])

end IntegerSplitCycleRowModels
