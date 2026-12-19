/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialHomotopyCriteria
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual split-cycle rows and their native homotopy model

The two adjacent short complexes have actual native splittings. Their
maps factor the original differential. For a complete complex shape
whose neighbour graph is an index permutation, the split maps construct
the zero-differential homology model and a native homotopy equivalence.
No boundedness or expected model isomorphism is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace CategoryTheory.ShortComplex

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {B Z H X W : C} {b : B ⟶ Z} {p : Z ⟶ H} {z : Z ⟶ X} {d : X ⟶ W}
  {hb : b ≫ p = 0} {hz : z ≫ d = 0}


private lemma nestedSplittingIdentity
    (s₁ : (ShortComplex.mk b p hb).Splitting)
    (s₂ : (ShortComplex.mk z d hz).Splitting) :
    s₂.r ≫ s₁.r ≫ b ≫ z + s₂.r ≫ p ≫ s₁.s ≫ z + d ≫ s₂.s = 𝟙 X := by
  calc
    s₂.r ≫ s₁.r ≫ b ≫ z + s₂.r ≫ p ≫ s₁.s ≫ z + d ≫ s₂.s =
        s₂.r ≫ (s₁.r ≫ b + p ≫ s₁.s) ≫ z + d ≫ s₂.s := by
          simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    _ = s₂.r ≫ z + d ≫ s₂.s := by
      rw [s₁.id]
      simp only [Category.id_comp, Category.comp_id]
    _ = 𝟙 X := s₂.id

end CategoryTheory.ShortComplex

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- The actual zero-differential complex on a graded family in the original
shape. This is the model object used below, constructed from its components. -/
def zeroDifferentialModel (H : ι → C) (c : ComplexShape ι) : HomologicalComplex C c where
  X := H
  d _ _ := 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

/-- Actual adjacent split-cycle rows for the original complex. The first row
is B → Z → H and the second is Z → K → B at the next index. The original
differential is their displayed composite, and the neighbour graph is the
actual index permutation. The fields are structural maps and splittings. -/
structure SplitCycleRows (K : HomologicalComplex C c) (e : ι ≃ ι) where
  B : ι → C
  Z : ι → C
  H : ι → C
  b : ∀ i, B i ⟶ Z i
  p : ∀ i, Z i ⟶ H i
  z : ∀ i, Z i ⟶ K.X i
  d : ∀ i, K.X i ⟶ B (e i)
  bp : ∀ i, b i ≫ p i = 0
  zd : ∀ i, z i ≫ d i = 0
  splitting₁ : ∀ i, (ShortComplex.mk (b i) (p i) (bp i)).Splitting
  splitting₂ : ∀ i, (ShortComplex.mk (z i) (d i) (zd i)).Splitting
  differential_eq : ∀ i, K.d i (e i) = d i ≫ b (e i) ≫ z (e i)
  rel_iff : ∀ i j, c.Rel i j ↔ e i = j

namespace SplitCycleRows

variable {K : HomologicalComplex C c} {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The actual split homology projection uses the cycles retraction followed
by the original homology quotient. Its chain-map equation follows from the
two adjacent split rows and the original differential factorization. -/
def homologyProjection : K ⟶ zeroDifferentialModel R.H c where
  f i := (R.splitting₂ i).r ≫ R.p i
  comm' := by
    intro i j hij
    obtain rfl := (R.rel_iff i j).mp hij
    dsimp
    rw [comp_zero, R.differential_eq]
    simp only [Category.assoc, (R.splitting₂ (e i)).f_r_assoc,
      R.bp, comp_zero]

/-- The actual split homology section uses the original quotient section
followed by the cycles inclusion. The original differential kills it. -/
def homologySection : zeroDifferentialModel R.H c ⟶ K where
  f i := (R.splitting₁ i).s ≫ R.z i
  comm' := by
    intro i j hij
    obtain rfl := (R.rel_iff i j).mp hij
    dsimp
    rw [zero_comp, R.differential_eq]
    simp only [Category.assoc]
    rw [← Category.assoc (R.z i) (R.d i) (R.b (e i) ≫ R.z (e i)),
      R.zd, zero_comp, comp_zero]

/-- The actual split homology section followed by its projection is the
identity of the constructed graded model. -/
lemma homologySection_comp_projection :
    R.homologySection ≫ R.homologyProjection = 𝟙 (zeroDifferentialModel R.H c) := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((R.splitting₁ i).s ≫ R.z i) ≫ ((R.splitting₂ i).r ≫ R.p i) = 𝟙 (R.H i)
  simp only [Category.assoc, (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).s_g]

private def rowHomComponent (i j : ι) : K.X i ⟶ K.X j := by
  classical
  exact if h : c.Rel j i then
    (R.splitting₂ i).r ≫ (R.splitting₁ i).r ≫
      eqToHom (congrArg R.B ((R.rel_iff j i).mp h).symm) ≫ (R.splitting₂ j).s
  else 0

private lemma rowHomComponent_successor (i : ι) :
    R.rowHomComponent (e i) i =
      (R.splitting₂ (e i)).r ≫ (R.splitting₁ (e i)).r ≫ (R.splitting₂ i).s := by
  classical
  have h : c.Rel i (e i) := (R.rel_iff i (e i)).mpr rfl
  simp only [rowHomComponent, dif_pos h, eqToHom_refl, Category.id_comp]

/-- The actual boundary sections give the native homotopy from the identity
to the split homology projector. Surjectivity of the index permutation
covers every index, with no endpoint or boundedness assumption. -/
def homotopyIdProjectionSection :
    Homotopy (𝟙 K) (R.homologyProjection ≫ R.homologySection) := by
  classical
  refine { hom := R.rowHomComponent, zero := ?_, comm := ?_ }
  · intro i j h
    simp only [rowHomComponent, dif_neg h]
  · intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [dNext_eq _ ((R.rel_iff (e j) (e (e j))).mpr rfl),
      prevD_eq _ ((R.rel_iff j (e j)).mpr rfl),
      rowHomComponent_successor, rowHomComponent_successor]
    change 𝟙 (K.X (e j)) =
      K.d (e j) (e (e j)) ≫
          ((R.splitting₂ (e (e j))).r ≫ (R.splitting₁ (e (e j))).r ≫
            (R.splitting₂ (e j)).s) +
        ((R.splitting₂ (e j)).r ≫ (R.splitting₁ (e j)).r ≫ (R.splitting₂ j).s) ≫
          K.d j (e j) +
        ((R.splitting₂ (e j)).r ≫ R.p (e j)) ≫
          ((R.splitting₁ (e j)).s ≫ R.z (e j))
    rw [R.differential_eq, R.differential_eq]
    simp only [Category.assoc, (R.splitting₂ (e (e j))).f_r_assoc,
      (R.splitting₁ (e (e j))).f_r_assoc, (R.splitting₂ j).s_g_assoc]
    simpa only [add_assoc, add_comm, add_left_comm] using
      (CategoryTheory.ShortComplex.nestedSplittingIdentity
        (R.splitting₁ (e j)) (R.splitting₂ (e j))).symm

/-- Actual split-cycle rows construct a native homotopy equivalence to the
zero-differential homology model. The model equivalence is a proved result. -/
def homotopyEquiv : HomotopyEquiv K (zeroDifferentialModel R.H c) where
  hom := R.homologyProjection
  inv := R.homologySection
  homotopyHomInvId := R.homotopyIdProjectionSection.symm
  homotopyInvHomId := Homotopy.ofEq R.homologySection_comp_projection

/-- The constructed split homology projection is a native quasi-isomorphism
because its explicit inverse and homotopies give the homology isomorphisms. -/
lemma quasiIso_homologyProjection : QuasiIso R.homologyProjection :=
  R.homotopyEquiv.quasiIso_hom

/-- The constructed split homology section is a native quasi-isomorphism
by the same actual homotopy equivalence. -/
lemma quasiIso_homologySection : QuasiIso R.homologySection :=
  R.homotopyEquiv.quasiIso_inv

/-- Actual projective boundary and homology terms make the original terms
projective: the two native splitting isomorphisms exhibit the two successive
binary biproducts. This is derived from the supplied original structures. -/
lemma projective_X_of_projective_boundaries_homology
    (hB : ∀ i, Projective (R.B i)) (hH : ∀ i, Projective (R.H i)) (i : ι) :
    Projective (K.X i) := by
  letI := hB i
  letI := hH i
  letI : Projective (R.Z i) :=
    Projective.of_iso (R.splitting₁ i).isoBinaryBiproduct.symm (by infer_instance)
  letI := hB (e i)
  exact Projective.of_iso (R.splitting₂ i).isoBinaryBiproduct.symm (by infer_instance)

end SplitCycleRows

end HomologicalComplex
