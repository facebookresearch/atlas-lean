/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowFunctorHomology

/-!
# The three projectors of specified split-cycle rows

The given adjacent splittings decompose each term into boundaries, chosen
homology representatives and the outgoing boundary term. The individual
boundary projectors are graded maps. Their sum is the actual contractible
chain endomorphism complementary to the homology retract.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- Project onto the incoming boundary summand in the specified term splitting. -/
def boundaryProjector (i : ι) : K.X i ⟶ K.X i :=
  (R.splitting₂ i).r ≫ (R.splitting₁ i).r ≫ R.b i ≫ R.z i

/-- Project onto the specified homology representatives in the original term. -/
def homologyProjector (i : ι) : K.X i ⟶ K.X i :=
  (R.splitting₂ i).r ≫ R.p i ≫ (R.splitting₁ i).s ≫ R.z i

/-- Project onto the outgoing boundary summand; this is a graded projector. -/
def outgoingProjector (i : ι) : K.X i ⟶ K.X i :=
  R.d i ≫ (R.splitting₂ i).s

/-- The three specified summands give the identity of the original term. -/
lemma projectors_sum (i : ι) :
    R.boundaryProjector i + R.homologyProjector i + R.outgoingProjector i = 𝟙 (K.X i) := by
  calc
    _ = (R.splitting₂ i).r ≫
        ((R.splitting₁ i).r ≫ R.b i + R.p i ≫ (R.splitting₁ i).s) ≫ R.z i +
        R.d i ≫ (R.splitting₂ i).s := by
      simp only [boundaryProjector, homologyProjector, outgoingProjector,
        Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    _ = (R.splitting₂ i).r ≫ R.z i + R.d i ≫ (R.splitting₂ i).s := by
      rw [(R.splitting₁ i).id]
      simp only [Category.id_comp]
    _ = 𝟙 (K.X i) := (R.splitting₂ i).id

/-- The incoming boundary projection is idempotent. -/
lemma boundaryProjector_idempotent (i : ι) :
    R.boundaryProjector i ≫ R.boundaryProjector i = R.boundaryProjector i := by
  simp only [boundaryProjector, Category.assoc,
    (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).f_r_assoc]

/-- The homology representative projection is idempotent. -/
lemma homologyProjector_idempotent (i : ι) :
    R.homologyProjector i ≫ R.homologyProjector i = R.homologyProjector i := by
  simp only [homologyProjector, Category.assoc,
    (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).s_g_assoc]

/-- The outgoing boundary projection is idempotent. -/
lemma outgoingProjector_idempotent (i : ι) :
    R.outgoingProjector i ≫ R.outgoingProjector i = R.outgoingProjector i := by
  simp only [outgoingProjector, Category.assoc, (R.splitting₂ i).s_g_assoc]

/-- Incoming boundaries have zero homology-representative component. -/
lemma boundaryProjector_homologyProjector (i : ι) :
    R.boundaryProjector i ≫ R.homologyProjector i = 0 := by
  simp only [boundaryProjector, homologyProjector, Category.assoc,
    (R.splitting₂ i).f_r_assoc, R.bp, zero_comp, comp_zero]

/-- Homology representatives have zero incoming boundary component. -/
lemma homologyProjector_boundaryProjector (i : ι) :
    R.homologyProjector i ≫ R.boundaryProjector i = 0 := by
  simp only [boundaryProjector, homologyProjector, Category.assoc,
    (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).s_r_assoc, comp_zero]

/-- Incoming boundaries have zero outgoing boundary component. -/
lemma boundaryProjector_outgoingProjector (i : ι) :
    R.boundaryProjector i ≫ R.outgoingProjector i = 0 := by
  simp only [boundaryProjector, outgoingProjector, Category.assoc,
    R.zd, zero_comp, comp_zero]

/-- Homology representatives have zero outgoing boundary component. -/
lemma homologyProjector_outgoingProjector (i : ι) :
    R.homologyProjector i ≫ R.outgoingProjector i = 0 := by
  simp only [homologyProjector, outgoingProjector, Category.assoc,
    R.zd, zero_comp, comp_zero]

/-- The outgoing summand has zero incoming boundary component. -/
lemma outgoingProjector_boundaryProjector (i : ι) :
    R.outgoingProjector i ≫ R.boundaryProjector i = 0 := by
  simp only [outgoingProjector, boundaryProjector, Category.assoc,
    (R.splitting₂ i).s_r_assoc, comp_zero]

/-- The outgoing summand has zero homology-representative component. -/
lemma outgoingProjector_homologyProjector (i : ι) :
    R.outgoingProjector i ≫ R.homologyProjector i = 0 := by
  simp only [outgoingProjector, homologyProjector, Category.assoc,
    (R.splitting₂ i).s_r_assoc, comp_zero]

/-- The actual chain endomorphism projecting to the given zero-differential model. -/
def homologyEndomorphism : K ⟶ K := R.homologyProjection ≫ R.homologySection

/-- The chain endomorphism has the displayed homology projector in every degree. -/
lemma homologyEndomorphism_f (i : ι) :
    R.homologyEndomorphism.f i = R.homologyProjector i := by
  simp only [homologyEndomorphism, HomologicalComplex.comp_f,
    homologyProjection, homologySection, homologyProjector, Category.assoc]

/-- The graded homology projector is the component of the specified chain retract. -/
lemma homologyProjector_eq (i : ι) :
    R.homologyProjector i = R.homologyProjection.f i ≫ R.homologySection.f i := by
  simpa only [homologyEndomorphism, HomologicalComplex.comp_f] using
    (R.homologyEndomorphism_f i).symm

/-- The homology chain endomorphism is idempotent by the actual section/retraction law. -/
lemma homologyEndomorphism_idempotent :
    R.homologyEndomorphism ≫ R.homologyEndomorphism = R.homologyEndomorphism := by
  calc
    _ = R.homologyProjection ≫
        (R.homologySection ≫ R.homologyProjection) ≫ R.homologySection := by
      simp only [homologyEndomorphism, Category.assoc]
    _ = R.homologyEndomorphism := by
      rw [R.homologySection_comp_projection]
      simp only [Category.id_comp, homologyEndomorphism]

/-- The complementary actual chain endomorphism consists of the two boundary summands. -/
def contractibleEndomorphism : K ⟶ K := 𝟙 K - R.homologyEndomorphism

/-- The complementary endomorphism is idempotent. -/
lemma contractibleEndomorphism_idempotent :
    R.contractibleEndomorphism ≫ R.contractibleEndomorphism =
      R.contractibleEndomorphism := by
  simp only [contractibleEndomorphism, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, R.homologyEndomorphism_idempotent,
    sub_self, sub_zero]

/-- The homology and contractible chain endomorphisms are orthogonal in this order. -/
lemma homologyEndomorphism_contractibleEndomorphism :
    R.homologyEndomorphism ≫ R.contractibleEndomorphism = 0 := by
  simp only [contractibleEndomorphism, Preadditive.comp_sub, Category.comp_id,
    R.homologyEndomorphism_idempotent, sub_self]

/-- The two actual chain endomorphisms are orthogonal in the reverse order. -/
lemma contractibleEndomorphism_homologyEndomorphism :
    R.contractibleEndomorphism ≫ R.homologyEndomorphism = 0 := by
  simp only [contractibleEndomorphism, Preadditive.sub_comp, Category.id_comp,
    R.homologyEndomorphism_idempotent, sub_self]

/-- The supplied homotopy contracts the complementary chain endomorphism to zero. -/
def contractibleEndomorphismHomotopy : Homotopy R.contractibleEndomorphism 0 :=
  Homotopy.equivSubZero R.homotopyIdProjectionSection

end HomologicalComplex.SplitCycleRows
