/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor
public import Mathlib.CategoryTheory.Whiskering

/-!
# Normalization and coefficient naturality for negative product models

Two actual diagrams for the same graded mixed coefficients and weight have
the same prescribed product terms and d+uε differential. Their term
normalizations therefore construct a natural cochain isomorphism. The
isomorphism retains every coefficient map and the existing first-weight
projection; its comparison of connecting homomorphisms is native snake
naturality on an earned short exact sequence.

Restriction along an index functor only restricts an already supplied actual
diagram. This supports coefficient naturality in an existing family of
models without asserting that a cyclic truncation tower or a periodic
product construction has been supplied. No homology outcome is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe uR uJ vJ uK vK

namespace MathlibExt.Algebra.Homology.NegativeCyclicCoefficientNormalization

variable {R : Type uR} [CommRing R]
    {J : Type uJ} [Category.{vJ} J]
    (F : J ⥤ GradedMixed R) (p : ℤ)
    (D E : NegativeCyclicDiagram F p)

/-- The actual term normalizations earn a cochain isomorphism on each coefficient object. -/
def objectNormalizationIso (j : J) : D.complex.obj j ≅ E.complex.obj j :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => D.termIso j n ≪≫ (E.termIso j n).symm) (by
      intro n m hnm
      change n + 1 = m at hnm
      subst m
      apply (cancel_mono (E.termIso j (n + 1)).hom).1
      change ((D.termIso j n).hom ≫ (E.termIso j n).inv) ≫
          (E.complex.obj j).d n (n + 1) ≫ (E.termIso j (n + 1)).hom =
        (D.complex.obj j).d n (n + 1) ≫
          ((D.termIso j (n + 1)).hom ≫ (E.termIso j (n + 1)).inv) ≫
            (E.termIso j (n + 1)).hom
      simp only [Category.assoc, E.differential_eq,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact (D.differential_eq j n).symm)

/-- The normalized cochain isomorphisms are natural in the original mixed coefficient maps. -/
def normalizationIso : D.complex ≅ E.complex :=
  NatIso.ofComponents (objectNormalizationIso F p D E) (by
    intro j k f
    apply HomologicalComplex.hom_ext
    intro n
    have hJ : (objectNormalizationIso F p D E j).hom.f n =
        (D.termIso j n).hom ≫ (E.termIso j n).inv := rfl
    have hK : (objectNormalizationIso F p D E k).hom.f n =
        (D.termIso k n).hom ≫ (E.termIso k n).inv := rfl
    simp only [HomologicalComplex.comp_f, hJ, hK]
    apply (cancel_mono (E.termIso k n).hom).1
    simp only [Category.assoc, D.map_eq, E.map_eq,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])

/-- The forward comparison is the original product normalization in every degree. -/
@[reassoc]
theorem normalizationIso_hom_f (j : J) (n : ℤ) :
    ((normalizationIso F p D E).hom.app j).f n ≫ (E.termIso j n).hom =
      (D.termIso j n).hom := by
  have h : ((normalizationIso F p D E).hom.app j).f n =
      (D.termIso j n).hom ≫ (E.termIso j n).inv := rfl
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse comparison has the reverse literal product normalization. -/
@[reassoc]
theorem normalizationIso_inv_f (j : J) (n : ℤ) :
    ((normalizationIso F p D E).inv.app j).f n ≫ (D.termIso j n).hom =
      (E.termIso j n).hom := by
  have h : ((normalizationIso F p D E).inv.app j).f n =
      (E.termIso j n).hom ≫ (D.termIso j n).inv := rfl
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Comparison with the same actual normalization is the identity cochain transformation. -/
@[simp]
theorem normalizationIso_refl : normalizationIso F p D D = Iso.refl D.complex := by
  apply Iso.ext
  apply NatTrans.ext
  funext j
  apply HomologicalComplex.hom_ext
  intro n
  change (D.termIso j n).hom ≫ (D.termIso j n).inv = 𝟙 _
  exact (D.termIso j n).hom_inv_id

/-- Comparing three actual normalizations retains the original composite term maps. -/
theorem normalizationIso_trans (H : NegativeCyclicDiagram F p) :
    normalizationIso F p D E ≪≫ normalizationIso F p E H = normalizationIso F p D H := by
  apply Iso.ext
  apply NatTrans.ext
  funext j
  apply HomologicalComplex.hom_ext
  intro n
  change ((D.termIso j n).hom ≫ (E.termIso j n).inv) ≫
      ((E.termIso j n).hom ≫ (H.termIso j n).inv) =
    (D.termIso j n).hom ≫ (H.termIso j n).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The inverse normalization comparison is the comparison with the two actual diagrams reversed. -/
theorem normalizationIso_symm :
    (normalizationIso F p D E).symm = normalizationIso F p E D := by
  apply Iso.ext
  apply NatTrans.ext
  funext j
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The same first-weight projection is preserved by the actual product normalization comparison. -/
theorem normalizationIso_projection :
    (normalizationIso F p D E).hom ≫ E.projection = D.projection := by
  apply NatTrans.ext
  funext j
  apply HomologicalComplex.hom_ext
  intro n
  change ((D.termIso j n).hom ≫ (E.termIso j n).inv) ≫
      (E.termIso j n).hom ≫
        MathlibExt.Algebra.Homology.WeightedClosedFormSpaces.firstProjection (F.obj j) p n =
    (D.termIso j n).hom ≫
      MathlibExt.Algebra.Homology.WeightedClosedFormSpaces.firstProjection (F.obj j) p n
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

section Restriction

variable {K : Type uK} [Category.{vK} K] (q : K ⥤ J)

/-- Restriction retains an existing actual diagram's complexes, product terms and coefficient maps. -/
def restrict : NegativeCyclicDiagram (q ⋙ F) p where
  complex := q ⋙ D.complex
  termIso k n := D.termIso (q.obj k) n
  differential_eq k n := D.differential_eq (q.obj k) n
  map_eq k l f n := D.map_eq (q.obj k) (q.obj l) (q.map f) n

/-- Restriction of the actual normalization comparison is its ordinary functor whiskering. -/
theorem normalizationIso_restrict :
    normalizationIso (q ⋙ F) p (restrict F p D q) (restrict F p E q) =
      Functor.isoWhiskerLeft q (normalizationIso F p D E) := by
  apply Iso.ext
  apply NatTrans.ext
  funext k
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- Restriction uses the same existing first-weight projection, with no new tower construction. -/
theorem restrict_projection :
    (restrict F p D q).projection = Functor.whiskerLeft q D.projection := by
  apply NatTrans.ext
  funext k
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end Restriction

section CoefficientSequences

variable [Abelian J] [∀ w : ℤ, (F ⋙ weightFunctor w).Additive]

/-- An original coefficient sequence has its earned three-term normalization isomorphism. -/
def sequenceNormalizationIso (S : ShortComplex J) : S.map D.complex ≅ S.map E.complex :=
  S.mapNatIso (normalizationIso F p D E)

/-- Actual coefficient-sequence maps commute with the normalization comparison on all three terms. -/
theorem sequenceNormalizationIso_naturality {S T : ShortComplex J} (φ : S ⟶ T) :
    D.complex.mapShortComplex.map φ ≫ (sequenceNormalizationIso F p D E T).hom =
      (sequenceNormalizationIso F p D E S).hom ≫ E.complex.mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact (normalizationIso F p D E).hom.naturality φ.τ₁
  · exact (normalizationIso F p D E).hom.naturality φ.τ₂
  · exact (normalizationIso F p D E).hom.naturality φ.τ₃

/-- A short exact sequence in one actual model transports through the earned normalization. -/
theorem sequenceNormalization_shortExact (S : ShortComplex J)
    (hS : (S.map D.complex).ShortExact) : (S.map E.complex).ShortExact :=
  ShortComplex.shortExact_of_iso (sequenceNormalizationIso F p D E S) hS

/-- The native negative connecting map commutes with the actual normalization comparison. -/
theorem connecting_normalization (S : ShortComplex J)
    (hcells : ∀ w n,
      (S.map (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.cellFunctor F w n)).ShortExact)
    (n : ℤ) :
    MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting F p D S hcells n ≫
        homologyMap (sequenceNormalizationIso F p D E S).hom.τ₁ (n + 1) =
      homologyMap (sequenceNormalizationIso F p D E S).hom.τ₃ n ≫
        MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.connecting F p E S hcells n :=
  HomologicalComplex.HomologySequence.δ_naturality
    (sequenceNormalizationIso F p D E S).hom
    (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.sequence_shortExact_of_cells
      F p D S hcells)
    (MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.sequence_shortExact_of_cells
      F p E S hcells) n (n + 1) (by rfl)

/-- Normalization, coefficient-sequence maps and the fixed first-weight projection form one square. -/
theorem sequenceNormalization_projection (S : ShortComplex J) :
    (sequenceNormalizationIso F p D E S).hom ≫
        MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap F p E S =
      MathlibExt.Algebra.Homology.NegativeCyclicCoefficientFunctor.firstWeightSequenceMap F p D S := by
  apply ShortComplex.hom_ext
  · exact congrArg (fun α => α.app S.X₁) (normalizationIso_projection F p D E)
  · exact congrArg (fun α => α.app S.X₂) (normalizationIso_projection F p D E)
  · exact congrArg (fun α => α.app S.X₃) (normalizationIso_projection F p D E)

end CoefficientSequences

end MathlibExt.Algebra.Homology.NegativeCyclicCoefficientNormalization
