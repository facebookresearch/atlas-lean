/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowBounds

/-!
# Canonical finite-window cohomology

For structural amplitude [e,d], the native projection/inclusion cospan
identifies Hⁿ(TK) with Hⁿ(T(τ≤b(τ≥a K))) whenever a+d≤n≤b+e. The
canonical choice is [a,b]=[n-d,n-e]. The isomorphism is obtained from
the two proved map criteria, without a bound on K in either direction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T : DerivedCategory C ⥤ DerivedCategory D) [T.CommShift ℤ] [T.IsTriangulated]
  (e d n a b : ℤ) [StructuralAmplitude T e d]
  (ha : a + d ≤ n) (hb : n ≤ b + e) (K : DerivedCategory C)

/-- The lower projection is invertible by its actual discarded-tail bound. -/
def lowerIso : (homologyFunctor D n).obj (T.obj K) ≅
    (homologyFunctor D n).obj (T.obj ((TStructure.t.truncGE a).obj K)) := by
  letI := lowerMap_isIso T e d n a K ha
  exact asIso (lowerMap T n a K)

/-- The upper inclusion is invertible by its actual discarded-tail bound. -/
def upperIso : (homologyFunctor D n).obj (T.obj ((window a b).obj K)) ≅
    (homologyFunctor D n).obj (T.obj ((TStructure.t.truncGE a).obj K)) := by
  letI := upperMap_isIso T e d n a b K hb
  exact asIso (upperMap T n a b K)

/-- The comparison goes through the actual common lower-truncated object. -/
def comparisonIso : (homologyFunctor D n).obj (T.obj K) ≅
    (homologyFunctor D n).obj (T.obj ((window a b).obj K)) :=
  lowerIso T e d n a ha K ≪≫ (upperIso T e d n a b hb K).symm

@[reassoc]
theorem comparisonIso_cospan :
    (comparisonIso T e d n a b ha hb K).hom ≫ upperMap T n a b K = lowerMap T n a K := by
  change (lowerMap T n a K ≫ (upperIso T e d n a b hb K).inv) ≫
    (upperIso T e d n a b hb K).hom = lowerMap T n a K
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The structural amplitude gives exactly the finite interval [n-d,n-e]. -/
def canonicalIso (K : DerivedCategory C) : (homologyFunctor D n).obj (T.obj K) ≅
    (homologyFunctor D n).obj (T.obj ((window (n - d) (n - e)).obj K)) :=
  comparisonIso T e d n (n - d) (n - e)
    (le_of_eq (sub_add_cancel n d)) (le_of_eq (sub_add_cancel n e).symm) K

/-- The actual native cospan also characterizes the canonical comparison. -/
@[reassoc]
theorem canonicalIso_cospan : (canonicalIso T e d n K).hom ≫
    upperMap T n (n - d) (n - e) K = lowerMap T n (n - d) K :=
  comparisonIso_cospan T e d n (n - d) (n - e)
    (le_of_eq (sub_add_cancel n d)) (le_of_eq (sub_add_cancel n e).symm) K

/-- The comparison is natural in all derived morphisms, including roofs. -/
@[reassoc]
theorem comparisonIso_naturality {K L : DerivedCategory C} (f : K ⟶ L) :
    (homologyFunctor D n).map (T.map f) ≫ (comparisonIso T e d n a b ha hb L).hom =
      (comparisonIso T e d n a b ha hb K).hom ≫
        (homologyFunctor D n).map (T.map ((window a b).map f)) := by
  letI := upperMap_isIso T e d n a b L hb
  apply (cancel_mono (upperMap T n a b L)).mp
  rw [Category.assoc, comparisonIso_cospan, lowerMap_naturality,
    Category.assoc, upperMap_naturality, ← Category.assoc, comparisonIso_cospan]

/-- The pointwise comparisons form an actual natural isomorphism. -/
def comparisonNatIso : T ⋙ homologyFunctor D n ≅ window a b ⋙ T ⋙ homologyFunctor D n :=
  NatIso.ofComponents (comparisonIso T e d n a b ha hb)
    (fun f => comparisonIso_naturality T e d n a b ha hb f)

end DerivedCategory.FiniteWindow
