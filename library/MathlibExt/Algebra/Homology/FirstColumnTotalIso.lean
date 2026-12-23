/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TotalComplexFirstColumn

/-!
# Totalization of a bicomplex supported in its first column

For a first-quadrant bicomplex with an actual total, the first-column
inclusion is an isomorphism when every cell outside column zero is zero.
The degreewise inverse uses the total coproduct universal property and
the coordinate identification in column zero. The existing chain map
then supplies the isomorphism of complexes and its naturality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

local notation "c" => ComplexShape.down ℕ

variable (B : HomologicalComplex₂ C c c) [B.HasTotal c]

/-- The total coordinate map which retains column zero and kills the other columns. -/
def firstColumnTotalDegreeRetraction (n : ℕ) : (B.total c).X n ⟶ (B.X 0).X n :=
  B.totalDesc (fun p q h => by
    by_cases hp : p = 0
    · have hq : q = n := by
        change p + q = n at h
        simpa only [hp, Nat.zero_add] using h
      exact (HomologicalComplex₂.XXIsoOfEq C c c B hp hq).hom
    · exact 0)

@[reassoc]
theorem firstColumnTotalDegree_section_retraction (n : ℕ) :
    B.ιTotal c 0 n n (Nat.zero_add n) ≫ firstColumnTotalDegreeRetraction B n =
      𝟙 ((B.X 0).X n) := by
  simp [firstColumnTotalDegreeRetraction]

@[reassoc]
theorem firstColumnTotalDegree_retraction_section
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q)) (n : ℕ) :
    firstColumnTotalDegreeRetraction B n ≫ B.ιTotal c 0 n n (Nat.zero_add n) =
      𝟙 ((B.total c).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  by_cases hp : p = 0
  · subst p
    have hq : q = n := by
      change 0 + q = n at h
      simpa only [Nat.zero_add] using h
    subst q
    rw [← Category.assoc, firstColumnTotalDegree_section_retraction,
      Category.id_comp, Category.comp_id]
  · exact (hzero p q hp).eq_of_src _ _

/-- The actual degree coprojection from column zero is an isomorphism
under the support condition. -/
def firstColumnTotalDegreeIso
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q)) (n : ℕ) :
    (B.X 0).X n ≅ (B.total c).X n where
  hom := B.ιTotal c 0 n n (Nat.zero_add n)
  inv := firstColumnTotalDegreeRetraction B n
  hom_inv_id := firstColumnTotalDegree_section_retraction B n
  inv_hom_id := firstColumnTotalDegree_retraction_section B hzero n

/-- The existing first-column chain map is an isomorphism, proved on its actual components. -/
theorem firstColumnTotalInclusion_isIso
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q)) :
    IsIso (firstColumnTotalInclusion B) := by
  let _ : ∀ n : ℕ, IsIso ((firstColumnTotalInclusion B).f n) := fun n => by
    rw [firstColumnTotalInclusion_f]
    exact (firstColumnTotalDegreeIso B hzero n).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components (firstColumnTotalInclusion B)

/-- The first column identifies with the native total through the original inclusion. -/
def firstColumnTotalIso
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q)) : B.X 0 ≅ B.total c := by
  letI := firstColumnTotalInclusion_isIso B hzero
  exact asIso (firstColumnTotalInclusion B)

@[simp]
theorem firstColumnTotalIso_hom
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q)) :
    (firstColumnTotalIso B hzero).hom = firstColumnTotalInclusion B := rfl

variable {B} {B' : HomologicalComplex₂ C c c} [B'.HasTotal c]

/-- The isomorphic first-column comparison retains the naturality of the original chain map. -/
@[reassoc]
theorem firstColumnTotalIso_hom_naturality
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q))
    (hzero' : ∀ p q : ℕ, p ≠ 0 → IsZero ((B'.X p).X q)) (φ : B ⟶ B') :
    (firstColumnTotalIso B hzero).hom ≫ total.map φ c =
      φ.f 0 ≫ (firstColumnTotalIso B' hzero').hom :=
  firstColumnTotalInclusion_naturality φ

@[reassoc]
theorem firstColumnTotalIso_inv_naturality
    (hzero : ∀ p q : ℕ, p ≠ 0 → IsZero ((B.X p).X q))
    (hzero' : ∀ p q : ℕ, p ≠ 0 → IsZero ((B'.X p).X q)) (φ : B ⟶ B') :
    (firstColumnTotalIso B hzero).inv ≫ φ.f 0 =
      total.map φ c ≫ (firstColumnTotalIso B' hzero').inv := by
  apply (cancel_mono (firstColumnTotalIso B' hzero').hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← firstColumnTotalIso_hom_naturality hzero hzero' φ]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HomologicalComplex₂
