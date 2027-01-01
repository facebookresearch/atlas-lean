/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ModuleBiproductExactSequence
public import Mathlib.Tactic

/-!
# Interior and empty-index checks for module biproduct sequences

Two copies of the split integer row `ℤ → ℤ ⊞ ℤ → ℤ` have an exact objectwise biproduct.
The second transition is checked through both family projections. The middle right summand
has the nonzero output coordinate one, while the middle left summand comes from the preceding
transition and has zero output. Replacing the outgoing summand projection by the first projection
makes the preceding composite nonzero. A length-two sequence with an empty family index is exact
at its interior object, which is the zero module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace ModuleBiproductInteriorEmpty

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The integer row retains the first summand and projects onto the second summand. -/
def splitRow : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) (biprod.snd : Z ⊞ Z ⟶ Z) (by simp)

/-- The row is exact by its constructed binary-biproduct splitting. -/
theorem splitRow_exact : splitRow.Exact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct Z Z).exact

/-- The split row is a two-arrow sequence with a nonzero interior term. -/
def splitSequence : ComposableArrows (ModuleCat.{0} ℤ) 2 := splitRow.toComposableArrows

/-- The two-arrow split sequence is exact at its interior term. -/
theorem splitSequence_exact : splitSequence.Exact := splitRow_exact.exact_toComposableArrows

/-- The finite family contains two split sequences, with separate output coordinates. -/
def family (_ : Fin 2) : ComposableArrows (ModuleCat.{0} ℤ) 2 := splitSequence

/-- The tested sequence is the provider's objectwise module biproduct construction. -/
def sumSequence : ComposableArrows (ModuleCat.{0} ℤ) 2 :=
  ComposableArrows.moduleBiproduct family

/-- The provider's exactness theorem applies to the two constructed component sequences. -/
theorem sumSequence_exact : sumSequence.Exact :=
  ComposableArrows.moduleBiproduct_exact family (fun _ => splitSequence_exact)

/-- The aggregate has zero adjacent composite by the provider's complex theorem. -/
theorem sumSequence_isComplex : sumSequence.IsComplex :=
  ComposableArrows.moduleBiproduct_isComplex family
    (fun _ => splitSequence_exact.toIsComplex)

/-- The interior short complex of the objectwise biproduct is exact. -/
theorem sumSequence_interior_exact :
    (sumSequence.sc' sumSequence_isComplex 0 1 2).Exact :=
  sumSequence_exact.exact' 0 1 2

/-- Projection of the second transition is the corresponding component summand projection. -/
theorem transition_projection (i : Fin 2) :
    sumSequence.map' 1 2 ≫ biproduct.π (fun _ : Fin 2 => Z) i =
      biproduct.π (fun _ : Fin 2 => Z ⊞ Z) i ≫ (biprod.snd : Z ⊞ Z ⟶ Z) := by
  change biproduct.map (fun _ : Fin 2 => (biprod.snd : Z ⊞ Z ⟶ Z)) ≫
      biproduct.π (fun _ : Fin 2 => Z) i = _
  exact biproduct.map_π _ i

/-- The right summand of the first family member maps to its own output coordinate. -/
theorem right_coordinate_zero :
    (biprod.inr : Z ⟶ Z ⊞ Z) ≫ biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      sumSequence.map' 1 2 ≫ biproduct.π (fun _ : Fin 2 => Z) 0 = 𝟙 Z := by
  change (biprod.inr : Z ⟶ Z ⊞ Z) ≫
      biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      biproduct.map (fun _ : Fin 2 => (biprod.snd : Z ⊞ Z ⟶ Z)) ≫
      biproduct.π (fun _ : Fin 2 => Z) 0 = 𝟙 Z
  simp

/-- The same interior vector has zero output in the other family coordinate. -/
theorem right_coordinate_one :
    (biprod.inr : Z ⟶ Z ⊞ Z) ≫ biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      sumSequence.map' 1 2 ≫ biproduct.π (fun _ : Fin 2 => Z) 1 = 0 := by
  change (biprod.inr : Z ⟶ Z ⊞ Z) ≫
      biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      biproduct.map (fun _ : Fin 2 => (biprod.snd : Z ⊞ Z ⟶ Z)) ≫
      biproduct.π (fun _ : Fin 2 => Z) 1 = 0
  simp

/-- The nonzero integer input one has output one in the retained family coordinate. -/
theorem right_coordinate_value :
    ((biprod.inr : Z ⟶ Z ⊞ Z) ≫ biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      sumSequence.map' 1 2 ≫ biproduct.π (fun _ : Fin 2 => Z) 0) (1 : ℤ) = 1 := by
  rw [right_coordinate_zero]
  rfl

/-- The middle first summand is the image of the preceding aggregate transition. -/
theorem first_transition_coordinate :
    biproduct.ι (fun _ : Fin 2 => Z) 0 ≫ sumSequence.map' 0 1 =
      (biprod.inl : Z ⟶ Z ⊞ Z) ≫ biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 := by
  change biproduct.ι (fun _ : Fin 2 => Z) 0 ≫
      biproduct.map (fun _ : Fin 2 => (biprod.inl : Z ⟶ Z ⊞ Z)) = _
  exact biproduct.ι_map _ 0

/-- The middle first summand has zero output through the following transition. -/
theorem left_coordinate_zero :
    (biprod.inl : Z ⟶ Z ⊞ Z) ≫ biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      sumSequence.map' 1 2 ≫ biproduct.π (fun _ : Fin 2 => Z) 0 = 0 := by
  change (biprod.inl : Z ⟶ Z ⊞ Z) ≫
      biproduct.ι (fun _ : Fin 2 => Z ⊞ Z) 0 ≫
      biproduct.map (fun _ : Fin 2 => (biprod.snd : Z ⊞ Z ⟶ Z)) ≫
      biproduct.π (fun _ : Fin 2 => Z) 0 = 0
  simp

/-- The wrong outgoing map projects each component onto its first summand. -/
def wrongProjection : sumSequence.obj' 1 ⟶ sumSequence.obj' 2 :=
  biproduct.map (fun _ : Fin 2 => (biprod.fst : Z ⊞ Z ⟶ Z))

/-- The wrong projection sends a preceding image coordinate to the identity. -/
theorem wrong_projection_coordinate :
    biproduct.ι (fun _ : Fin 2 => Z) 0 ≫ sumSequence.map' 0 1 ≫
      wrongProjection ≫ biproduct.π (fun _ : Fin 2 => Z) 0 = 𝟙 Z := by
  change biproduct.ι (fun _ : Fin 2 => Z) 0 ≫
      biproduct.map (fun _ : Fin 2 => (biprod.inl : Z ⟶ Z ⊞ Z)) ≫
      biproduct.map (fun _ : Fin 2 => (biprod.fst : Z ⊞ Z ⟶ Z)) ≫
      biproduct.π (fun _ : Fin 2 => Z) 0 = 𝟙 Z
  simp

/-- The wrong outgoing projection breaks the adjacent-zero-composite condition. -/
theorem wrong_projection_composite_ne_zero : sumSequence.map' 0 1 ≫ wrongProjection ≠ 0 := by
  intro h
  change biproduct.map (fun _ : Fin 2 => (biprod.inl : Z ⟶ Z ⊞ Z)) ≫
      biproduct.map (fun _ : Fin 2 => (biprod.fst : Z ⊞ Z ⟶ Z)) = 0 at h
  have hc := congrArg
    (fun f : (⨁ fun _ : Fin 2 => Z) ⟶ (⨁ fun _ : Fin 2 => Z) =>
      biproduct.ι (fun _ : Fin 2 => Z) 0 ≫ f ≫
        biproduct.π (fun _ : Fin 2 => Z) 0) h
  have hid : 𝟙 Z = 0 := by
    simpa [Category.assoc] using hc
  have hx := congrArg (fun m => m (1 : ℤ)) hid
  norm_num at hx

/-- The empty indexing family still consists of length-two sequences. -/
def emptyFamily : Empty → ComposableArrows (ModuleCat.{0} ℤ) 2 := fun i => nomatch i

/-- The provider construction is applied to the genuinely empty family. -/
def emptySequence : ComposableArrows (ModuleCat.{0} ℤ) 2 :=
  ComposableArrows.moduleBiproduct emptyFamily

/-- Empty-index exactness uses the provider's theorem with its vacuous component family. -/
theorem emptySequence_exact : emptySequence.Exact :=
  ComposableArrows.moduleBiproduct_exact emptyFamily (fun i => nomatch i)

/-- Every empty-biproduct object, including the interior object, is zero. -/
theorem emptySequence_object_isZero (j : Fin 3) : IsZero (emptySequence.obj j) := by
  change IsZero (⨁ fun i : Empty => (emptyFamily i).obj j)
  rw [IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext
  intro i
  cases i

/-- The advertised empty indexing type has an exact interior short complex. -/
theorem emptySequence_interior_exact :
    (emptySequence.sc' emptySequence_exact.toIsComplex 0 1 2).Exact :=
  emptySequence_exact.exact' 0 1 2

/-- The interior object of the empty family is the zero module. -/
theorem emptySequence_interior_isZero : IsZero (emptySequence.obj' 1) :=
  emptySequence_object_isZero 1

end ModuleBiproductInteriorEmpty
