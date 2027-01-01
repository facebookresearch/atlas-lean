/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DownTotalRowCoordinates
public import MathlibExt.Algebra.Homology.TotalPrefixComplex

/-!
# The actual retained row inside a prefix term

The row-p cell is retained by the actual prefix-p projector. Composing
its native total inclusion with the image retraction gives a section of
the row coordinate on that actual prefix term. These split equations
are termwise inputs for the layer quotient chart.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

lemma downTotalRowInclusion_prefix (p n : ℤ) :
    K.downTotalRowInclusion p n ≫
        K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n =
      K.downTotalRowInclusion p n := by
  have hi : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (n - p, p) = n := by
    change (n - p) + p = n
    exact sub_add_cancel n p
  change K.ιTotal (ComplexShape.down ℤ) (n - p) p n hi ≫
      K.totalTermProjector (ComplexShape.down ℤ) (fun j : ℤ => j ≤ p) n =
    K.ιTotal (ComplexShape.down ℤ) (n - p) p n hi
  exact K.ι_totalTermProjector_of_keep (ComplexShape.down ℤ)
    (fun j : ℤ => j ≤ p) n (n - p) p hi (le_refl p)

noncomputable def downPrefixRowSection (p n : ℤ) :
    (K.downIntegerRowComplex p).X n ⟶
      (K.totalPrefixComplex (ComplexShape.down ℤ) p).X n :=
  K.downTotalRowInclusion p n ≫ K.totalPrefixTermRetraction (ComplexShape.down ℤ) p n

noncomputable def downPrefixRowProjection (p n : ℤ) :
    (K.totalPrefixComplex (ComplexShape.down ℤ) p).X n ⟶
      (K.downIntegerRowComplex p).X n :=
  (K.totalPrefixInclusion (ComplexShape.down ℤ) p).f n ≫ K.downTotalRowProjection p n

lemma downPrefixRowSection_inclusion (p n : ℤ) :
    K.downPrefixRowSection p n ≫
        (K.totalPrefixInclusion (ComplexShape.down ℤ) p).f n =
      K.downTotalRowInclusion p n := by
  let P := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n
  change (K.downTotalRowInclusion p n ≫ factorThruImage P) ≫ image.ι P =
    K.downTotalRowInclusion p n
  rw [Category.assoc, image.fac, K.downTotalRowInclusion_prefix]

lemma downPrefixRowSection_projection (p n : ℤ) :
    K.downPrefixRowSection p n ≫ K.downPrefixRowProjection p n =
      𝟙 ((K.downIntegerRowComplex p).X n) := by
  let P := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n
  change (K.downTotalRowInclusion p n ≫ factorThruImage P) ≫
      (image.ι P ≫ K.downTotalRowProjection p n) =
    𝟙 ((K.downIntegerRowComplex p).X n)
  calc
    (K.downTotalRowInclusion p n ≫ factorThruImage P) ≫
        (image.ι P ≫ K.downTotalRowProjection p n) =
      (K.downTotalRowInclusion p n ≫ (factorThruImage P ≫ image.ι P)) ≫
        K.downTotalRowProjection p n := by simp only [Category.assoc]
    _ = (K.downTotalRowInclusion p n ≫ P) ≫ K.downTotalRowProjection p n := by
      rw [image.fac]
    _ = 𝟙 ((K.downIntegerRowComplex p).X n) := by
      rw [K.downTotalRowInclusion_prefix, K.downTotalRowInclusion_projection]

end HomologicalComplex₂
