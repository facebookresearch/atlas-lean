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
# Split-cycle rows and their homotopy model

Two adjacent split short complexes factor the differential along an index permutation. Their
retractions and sections define chain maps between the complex and the canonical zero-
differential complex of the graded homology objects. The two splitting identities give inverse
homotopies.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace CategoryTheory.ShortComplex

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {B Z H X W : C} {b : B ⟶ Z} {p : Z ⟶ H} {z : Z ⟶ X} {d : X ⟶ W}
  {hb : b ≫ p = 0} {hz : z ≫ d = 0}


/-- Two adjacent splittings decompose the identity into the boundary, homology and outgoing
components.

Source: derived here. -/
lemma nestedSplittingIdentity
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

/-- Two families of split short complexes B → Z → H and Z → K → B factor the differential along the
given index permutation.

Source: derived here. -/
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

/-- The cycles retraction followed by the homology quotient defines the projection to the canonical
zero-differential complex.

Source: derived here. -/
def homologyProjection : K ⟶ ((zeroDifferentialFunctor c).obj R.H) where
  f i := (R.splitting₂ i).r ≫ R.p i
  comm' := by
    intro i j hij
    obtain rfl := (R.rel_iff i j).mp hij
    have hz : R.z (e i) ≫ (R.splitting₂ (e i)).r = 𝟙 (R.Z (e i)) :=
      (R.splitting₂ (e i)).f_r
    change ((R.splitting₂ i).r ≫ R.p i) ≫ (0 : R.H i ⟶ R.H (e i)) =
      K.d i (e i) ≫ ((R.splitting₂ (e i)).r ≫ R.p (e i))
    rw [comp_zero, R.differential_eq]
    simp only [Category.assoc]
    rw [← Category.assoc (R.z (e i)) (R.splitting₂ (e i)).r (R.p (e i)),
      hz, Category.id_comp, R.bp, comp_zero]

/-- The homology section followed by the cycles inclusion defines a chain map from the canonical
zero-differential complex.

Source: derived here. -/
def homologySection : ((zeroDifferentialFunctor c).obj R.H) ⟶ K where
  f i := (R.splitting₁ i).s ≫ R.z i
  comm' := by
    intro i j hij
    obtain rfl := (R.rel_iff i j).mp hij
    let s : R.H i ⟶ R.Z i := (R.splitting₁ i).s
    have hz : R.z i ≫ K.d i (e i) = 0 := by
      rw [R.differential_eq,
        ← Category.assoc (R.z i) (R.d i) (R.b (e i) ≫ R.z (e i)),
        R.zd, zero_comp]
    change (s ≫ R.z i) ≫ K.d i (e i) =
      (0 : R.H i ⟶ R.H (e i)) ≫ ((R.splitting₁ (e i)).s ≫ R.z (e i))
    rw [zero_comp, Category.assoc, hz, comp_zero]

/-- The homology section followed by its projection is the identity of the zero-differential
complex.

Source: derived here. -/
lemma homologySection_comp_projection :
    R.homologySection ≫ R.homologyProjection = 𝟙 (((zeroDifferentialFunctor c).obj R.H)) := by
  apply HomologicalComplex.hom_ext
  intro i
  change ((R.splitting₁ i).s ≫ R.z i) ≫ ((R.splitting₂ i).r ≫ R.p i) = 𝟙 (R.H i)
  simp only [Category.assoc, (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).s_g]

/-- The boundary retractions and outgoing section give the homotopy component along a shape
relation, and zero otherwise.

Source: derived here. -/
def rowHomComponent (i j : ι) : K.X i ⟶ K.X j := by
  classical
  exact if h : c.Rel j i then
    (R.splitting₂ i).r ≫ (R.splitting₁ i).r ≫
      eqToHom (congrArg R.B ((R.rel_iff j i).mp h).symm) ≫ (R.splitting₂ j).s
  else 0

/-- At a successor pair, the homotopy component is the composite of the two boundary retractions and
the outgoing section.

Source: derived here. -/
lemma rowHomComponent_successor (i : ι) :
    R.rowHomComponent (e i) i =
      (R.splitting₂ (e i)).r ≫ (R.splitting₁ (e i)).r ≫ (R.splitting₂ i).s := by
  classical
  have h : c.Rel i (e i) := (R.rel_iff i (e i)).mpr rfl
  simp only [rowHomComponent, dite_eq_left h, eqToHom_refl, Category.id_comp]

/-- The boundary sections give a homotopy from the identity to the homology projector.

Source: derived here. -/
def homotopyIdProjectionSection :
    Homotopy (𝟙 K) (R.homologyProjection ≫ R.homologySection) := by
  classical
  refine { hom := R.rowHomComponent, zero := ?_, comm := ?_ }
  · intro i j h
    simp only [rowHomComponent, dite_eq_right h]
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

/-- Split-cycle rows give a homotopy equivalence with their canonical zero-differential homology
complex.

Source: derived here. -/
def homotopyEquiv : HomotopyEquiv K (((zeroDifferentialFunctor c).obj R.H)) where
  hom := R.homologyProjection
  inv := R.homologySection
  homotopyHomInvId := R.homotopyIdProjectionSection.symm
  homotopyInvHomId := Homotopy.ofEq R.homologySection_comp_projection

/-- The homology projection of split-cycle rows is a quasi-isomorphism.

Source: derived here. -/
lemma quasiIso_homologyProjection : QuasiIso R.homologyProjection :=
  R.homotopyEquiv.quasiIso_hom

/-- The homology section of split-cycle rows is a quasi-isomorphism.

Source: derived here. -/
lemma quasiIso_homologySection : QuasiIso R.homologySection :=
  R.homotopyEquiv.quasiIso_inv

/-- Projective boundary and homology objects make each complex term projective through the two
splitting biproducts.

Source: derived here. -/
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
