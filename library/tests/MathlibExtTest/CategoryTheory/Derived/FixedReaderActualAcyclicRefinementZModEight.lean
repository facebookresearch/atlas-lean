/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderNativeResolutionDetection
public import MathlibExtTest.CategoryTheory.Derived.RelativeTensorAcyclicZModEight
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Distinct actual quasi-isomorphism refinements and fixed tensor-reader values

The original nonsplit integral eight-complex $A$ is acyclic. Its identity and
zero endomorphisms are distinct original cochain maps, but both are genuine
quasi-isomorphisms. The zero map's localized image is an invertible idempotent,
hence the identity. This uses the actual quasi-isomorphism localization, without
claiming that the original complex is contractible.

For the fixed tensor reader and original constant coefficient, the two original
refinements have the same relative model coefficient. Structural native models
earn that equality. Raw tensoring still fails quasi-isomorphism preservation
of the original zero-to-acyclic map, as proved in the existing nonsplit client.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MonoidalCategory
open MathlibExtTest.RelativeTensorAcyclicZModEight
open scoped ZeroObject TensorProduct

namespace MathlibExtTest.FixedReaderActualAcyclicRefinementZModEight

/-- **The original category is the native integer cochain category in natural degrees.**
It contains the actual nonsplit integral eight-complex and its original maps.

Source: derived here. -/
abbrev complexes := CochainComplex (ModuleCat.{0} ℤ) ℕ

/-- **The weak class is the native original quasi-isomorphism property.**
No model-equivalence predicate or raw tensor preservation is used in its place.

Source: derived here. -/
abbrev weak := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)

/-- **The zero endomorphism of the original acyclic complex is a genuine quasi-isomorphism.**
Both source and target are exact at every original degree, so native homology
gives the weak-map witness without a contractibility premise.

Source: derived here. -/
theorem original_zero_endomorphism_weak : weak (0 : originalComplex ⟶ originalComplex) := by
  apply (quasiIso_iff _).2
  intro n
  exact (quasiIsoAt_iff_exactAt _ n (originalComplex_acyclic n)).2 (originalComplex_acyclic n)

/-- **The original identity and zero endomorphisms are distinct cochain maps.**
Their degree-zero components are the identity and zero on the integer module,
which take $1$ to different integers.

Source: derived here. -/
theorem original_identity_ne_zero :
    (𝟙 originalComplex : originalComplex ⟶ originalComplex) ≠ 0 := by
  intro heq
  have h0 := congrArg (fun f : originalComplex ⟶ originalComplex => f.f 0) heq
  have h10 : (1 : ℤ) = 0 := by
    simpa using congrArg (fun f : integers ⟶ integers => f (1 : ℤ)) h0
  exact (by decide : (1 : ℤ) ≠ 0) h10

/-- **The localized zero endomorphism is the identity.**
Its native quasi-isomorphism witness makes it invertible after localization.
Functoriality preserves its original idempotence, and cancellation proves
that the resulting invertible idempotent is the identity.

Source: derived here. -/
theorem localized_original_zero_is_identity :
    weak.Q.map (0 : originalComplex ⟶ originalComplex) = 𝟙 (weak.Q.obj originalComplex) := by
  letI : IsIso (weak.Q.map (0 : originalComplex ⟶ originalComplex)) :=
    Localization.inverts weak.Q weak _ original_zero_endomorphism_weak
  have hi : weak.Q.map (0 : originalComplex ⟶ originalComplex) ≫
      weak.Q.map (0 : originalComplex ⟶ originalComplex) =
      weak.Q.map (0 : originalComplex ⟶ originalComplex) := by
    rw [← weak.Q.map_comp, zero_comp]
  apply (cancel_epi (weak.Q.map (0 : originalComplex ⟶ originalComplex))).1
  rw [hi, Category.comp_id]

/-- **The two distinct actual cochain refinements have the same literal localization image.**
The identity and zero endomorphisms of the original acyclic complex are identified
by the actual quasi-isomorphism localization, without identifying them as raw maps.

Source: derived here. -/
theorem localized_original_identity_eq_zero :
    weak.Q.map (𝟙 originalComplex) = weak.Q.map (0 : originalComplex ⟶ originalComplex) := by
  rw [Functor.map_id, localized_original_zero_is_identity]

private abbrev T := (Functor.const complexes).obj integers
private abbrev T' := (Functor.const complexes).obj residue
private abbrev Φ := LocalizerMorphism.id weak
private abbrev L := weak.Q
private abbrev ω := (Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm

private lemma constant_derives (M : ModuleCat.{0} ℤ) :
    Φ.Derives ((Functor.const complexes).obj M) := by
  intro X Y f hf
  change IsIso (𝟙 M)
  infer_instance

private lemma constant_hasRF (M : ModuleCat.{0} ℤ) :
    ((Functor.const complexes).obj M).HasRightDerivedFunctor weak := by
  letI : ((Functor.const complexes).obj M).HasPointwiseRightDerivedFunctor weak :=
    (constant_derives M).hasPointwiseRightDerivedFunctor
  infer_instance

private def originalTensorCoefficient : T ⋙ tensorEight ⟶ Φ.functor ⋙ T' where
  app _ := (λ_ residue).hom
  naturality X Y f := by simp only [Functor.comp_map, Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- **The fixed tensor-reader value retains the original target cochain refinement.**
It is the tensor-unit coefficient followed by the original constant coefficient
functor image of the specified endomorphism of the acyclic complex.

Source: derived here. -/
def actualTensorReaderValue (v : originalComplex ⟶ originalComplex) :
    tensorEight.obj integers ⟶ residue :=
  (λ_ residue).hom ≫ ((Functor.const complexes).obj residue).map v

/-- **The fixed original tensor-reader coefficient has equal values on the two actual refinements.**
Use the original source identity replacement at $A$ and target refinements
$1_A,0_A$. Their actual localized images agree, and the native original
relative-model criterion proves equal coefficient values after the fixed reader.
No raw reader faithfulness or tensor quasi-isomorphism preservation is assumed.

Source: derived here. -/
theorem fixedReader_actual_refinement_values_equal :
    (𝟙 originalComplex : originalComplex ⟶ originalComplex) ≠ 0 ∧
      weak.Q.map (𝟙 originalComplex) = weak.Q.map (0 : originalComplex ⟶ originalComplex) ∧
      actualTensorReaderValue (𝟙 originalComplex) =
        actualTensorReaderValue (0 : originalComplex ⟶ originalComplex) := by
  letI : T.HasRightDerivedFunctor weak := constant_hasRF integers
  letI : T'.HasRightDerivedFunctor weak := constant_hasRF residue
  have hv : weak (𝟙 originalComplex) := weak.id_mem _
  have hs := fixedReaderOriginalModelCoefficient_eq_of_target_localization_eq
    Φ L L (𝟭 _) ω T' T tensorEight Φ (constant_derives integers) Φ (constant_derives residue)
    originalTensorCoefficient originalComplex (𝟙 originalComplex) hv
    (𝟙 originalComplex) (0 : originalComplex ⟶ originalComplex) hv
    original_zero_endomorphism_weak localized_original_identity_eq_zero
  exact ⟨original_identity_ne_zero, localized_original_identity_eq_zero, hs⟩

end MathlibExtTest.FixedReaderActualAcyclicRefinementZModEight
