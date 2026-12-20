/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPasting

/-!
# The degree-raising matrix for endpoint pasting

For integer chain complexes, the homotopy between cofiber maps has shifted
diagonal entry −a and unshifted diagonal entry b. Its off-diagonal entries
are zero. The native null-homotopic-map construction supplies its differential.
The four reader equations below describe that differential using the
endpoint homotopy equations.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G F' G' : ChainComplex C ℤ}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- The canonical down-shape relation between adjacent integer degrees. -/
lemma integerDownRel (n : ℤ) : (ComplexShape.down ℤ).Rel n (n - 1) := by
  change n - 1 + 1 = n
  omega

/-- The supported degree-raising matrix with diagonals −a and b. -/
def endpointPastingFamily (i j : ℤ) (_hij : (ComplexShape.down ℤ).Rel j i) :
    (homotopyCofiber φ).X i ⟶ (homotopyCofiber φ').X j :=
  fstX φ i (i - 1) (integerDownRel i) ≫
      (-a.hom (i - 1) (j - 1)) ≫
        inlX φ' (j - 1) j (integerDownRel j) +
    sndX φ i ≫ b.hom i j ≫ inrX φ' j

/-- The shifted input of the matrix is the negative left homotopy followed by inclusion. -/
@[reassoc (attr := simp)]
lemma inlX_endpointPastingFamily (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX φ (i - 1) i (integerDownRel i) ≫
        endpointPastingFamily φ φ' a b i j hij =
      (-a.hom (i - 1) (j - 1)) ≫
        inlX φ' (j - 1) j (integerDownRel j) := by
  simp only [endpointPastingFamily, comp_add, Category.assoc,
    inlX_fstX_assoc, inlX_sndX_assoc, zero_comp, id_comp, add_zero]

/-- The unshifted input of the matrix is the right homotopy followed by inclusion. -/
@[reassoc (attr := simp)]
lemma inrX_endpointPastingFamily (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX φ i ≫ endpointPastingFamily φ φ' a b i j hij =
      b.hom i j ≫ inrX φ' j := by
  simp only [endpointPastingFamily, comp_add, Category.assoc,
    inrX_fstX_assoc, inrX_sndX_assoc, zero_comp, id_comp, zero_add]

/-- The shifted projection of the matrix is the source projection followed by −a. -/
@[reassoc (attr := simp)]
lemma endpointPastingFamily_fstX (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    endpointPastingFamily φ φ' a b i j hij ≫
        fstX φ' j (j - 1) (integerDownRel j) =
      fstX φ i (i - 1) (integerDownRel i) ≫
        (-a.hom (i - 1) (j - 1)) := by
  simp only [endpointPastingFamily, add_comp, Category.assoc,
    inlX_fstX, comp_id, inrX_fstX, comp_zero, add_zero]

/-- The unshifted projection of the matrix is the source projection followed by b. -/
@[reassoc (attr := simp)]
lemma endpointPastingFamily_sndX (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    endpointPastingFamily φ φ' a b i j hij ≫ sndX φ' j =
      sndX φ i ≫ b.hom i j := by
  simp only [endpointPastingFamily, add_comp, Category.assoc,
    inlX_sndX, comp_zero, inrX_sndX, comp_id, zero_add]

/-- The native differential of the supported pasting family. -/
def endpointPastingNullMap :
    homotopyCofiber φ ⟶ homotopyCofiber φ' :=
  Homotopy.nullHomotopicMap' (endpointPastingFamily φ φ' a b)

/-- Its degree-n component has the two native homotopy differential terms. -/
lemma endpointPastingNullMap_f (n : ℤ) :
    (endpointPastingNullMap φ φ' a b).f n =
      (homotopyCofiber φ).d n (n - 1) ≫
          endpointPastingFamily φ φ' a b (n - 1) n (integerDownRel n) +
        endpointPastingFamily φ φ' a b n (n + 1)
          (show (ComplexShape.down ℤ).Rel (n + 1) n by
            simpa using integerDownRel (n + 1)) ≫
          (homotopyCofiber φ').d (n + 1) n := by
  simpa only [show (n + 1 : ℤ) - 1 = n by omega] using
    (Homotopy.nullHomotopicMap'_f
      (show (ComplexShape.down ℤ).Rel (n + 1) n by simpa using integerDownRel (n + 1))
      (integerDownRel n) (endpointPastingFamily φ φ' a b))

/-- The left endpoint homotopy equation in adjacent integer coordinates. -/
lemma endpointLeftDifference (n : ℤ) :
    u₀.f (n - 1) - u₁.f (n - 1) =
      F.d (n - 1) (n - 2) ≫ a.hom (n - 2) (n - 1) +
        a.hom (n - 1) n ≫ F'.d n (n - 1) := by
  have h := a.comm (n - 1)
  rw [HomologicalComplex.dNext_eq _ (integerDownRel (n - 1)),
    HomologicalComplex.prevD_eq _ (integerDownRel n)] at h
  simpa only [show (n - 1 : ℤ) - 1 = n - 2 by omega] using
    (sub_eq_iff_eq_add.mpr h)

/-- The right endpoint homotopy equation in adjacent integer coordinates. -/
lemma endpointRightDifference (n : ℤ) :
    v₀.f n - v₁.f n =
      G.d n (n - 1) ≫ b.hom (n - 1) n +
        b.hom n (n + 1) ≫ G'.d (n + 1) n := by
  have h := b.comm n
  rw [HomologicalComplex.dNext_eq _ (integerDownRel n),
    HomologicalComplex.prevD_eq _
      (show (ComplexShape.down ℤ).Rel (n + 1) n by simpa using integerDownRel (n + 1))]
    at h
  exact sub_eq_iff_eq_add.mpr h

end HomologicalComplex.homotopyCofiber
