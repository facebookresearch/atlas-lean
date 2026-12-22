/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import MathlibExt.Algebra.Homology.DownIntegerRowComplex
public import Mathlib.Algebra.Homology.TotalComplex
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual cell coordinates in the supplied integer total

The row-p cell of total degree n is indexed by (n-p,p). Native totalDesc
projects to that cell, and native iotaTotal includes it. Their split
identity is termwise; differential compatibility with a retained prefix
or its quotient is a separate obligation.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

noncomputable def downTotalRowInclusion (p n : ℤ) :
    (K.downIntegerRowComplex p).X n ⟶ (K.total (ComplexShape.down ℤ)).X n :=
  K.ιTotal (ComplexShape.down ℤ) (n - p) p n (by
    change (n - p) + p = n
    omega)

noncomputable def downTotalRowProjection (p n : ℤ) :
    (K.total (ComplexShape.down ℤ)).X n ⟶ (K.downIntegerRowComplex p).X n :=
  K.totalDesc (fun i j hi => if hj : j = p then eqToHom (by
    change (K.X i).X j = (K.X (n - p)).X p
    have hsum : i + j = n := by
      change i + j = n at hi
      exact hi
    have hi' : i = n - p := by omega
    subst j
    rw [hi']) else 0)

lemma downTotalRowInclusion_projection (p n : ℤ) :
    K.downTotalRowInclusion p n ≫ K.downTotalRowProjection p n =
      𝟙 ((K.downIntegerRowComplex p).X n) := by
  let hi : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (n - p, p) = n := by
    change (n - p) + p = n
    omega
  change K.ιTotal (ComplexShape.down ℤ) (n - p) p n hi ≫
      K.downTotalRowProjection p n = 𝟙 ((K.X (n - p)).X p)
  dsimp only [downTotalRowProjection, downIntegerRowComplex]
  erw [K.ι_totalDesc (c₁₂ := ComplexShape.down ℤ)
    (i₁₂ := n) (A := (K.X (n - p)).X p) _ (n - p) p hi]
  let X := (K.X (n - p)).X p
  change dite (p = p) (fun _ => eqToHom (rfl : X = X)) (fun _ => (0 : X ⟶ X)) = 𝟙 X
  calc
    _ = eqToHom (rfl : X = X) := dif_pos (rfl : p = p)
    _ = _ := eqToHom_refl X rfl

lemma ι_downTotalRowProjection_of_ne (p i j n : ℤ)
    (hi : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (i, j) = n) (hj : j ≠ p) :
    K.ιTotal (ComplexShape.down ℤ) i j n hi ≫
      K.downTotalRowProjection p n = 0 := by
  dsimp only [downTotalRowProjection]
  rw [HomologicalComplex₂.ι_totalDesc]
  simp only [dif_neg hj]

instance downTotalRowInclusion_mono (p n : ℤ) :
    Mono (K.downTotalRowInclusion p n) where
  right_cancellation {Z} f g h := by
    have h' := congrArg (fun t => t ≫ K.downTotalRowProjection p n) h
    simpa only [Category.assoc, K.downTotalRowInclusion_projection,
      Category.comp_id] using h'

instance downTotalRowProjection_epi (p n : ℤ) :
    Epi (K.downTotalRowProjection p n) where
  left_cancellation {Z} f g h := by
    have h' := congrArg (fun t => K.downTotalRowInclusion p n ≫ t) h
    simpa only [← Category.assoc, K.downTotalRowInclusion_projection,
      Category.id_comp] using h'

end HomologicalComplex₂
