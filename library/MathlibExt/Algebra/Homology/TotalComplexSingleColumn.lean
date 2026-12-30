/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
meta import Lean.Elab.Tactic.Omega

/-!
# The actual integer total of a bicomplex with only column zero

Native totalDesc and the original summand inclusions give the actual
column/total isomorphism. The native tensor signs have vertical sign one
in column zero. Horizontal homology in degree zero is the same column
through the canonical zero-differential homology comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The original total projection retains column zero and kills every other summand. -/
def zeroColumnTotalProjection (n : ℤ) : (M.total (.down ℤ)).X n ⟶ (M.X 0).X n :=
  M.totalDesc (c₁₂ := ComplexShape.down ℤ) (A := (M.X 0).X n) (i₁₂ := n)
    (fun i j h => if hi : i = 0 then eqToHom (by
      have hj : j = n := by
        change i + j = n at h
        simpa only [hi, zero_add] using h
      subst i
      subst j
      rfl) else 0)

/-- Reading the original column-zero summand recovers its original term. -/
theorem zeroColumn_ι_projection (n : ℤ) :
    M.ιTotal (.down ℤ) 0 n n (zero_add n) ≫ zeroColumnTotalProjection M n = 𝟙 _ := by
  unfold zeroColumnTotalProjection
  refine Eq.trans (HomologicalComplex₂.ι_totalDesc M (c₁₂ := ComplexShape.down ℤ)
    (A := (M.X 0).X n) (i₁₂ := n) _ 0 n (zero_add n)) ?_
  simp only [dite_eq_left rfl, eqToHom_refl]

variable (hcol : ∀ i : ℤ, i ≠ 0 → ∀ r : ℤ, IsZero ((M.X i).X r))

include hcol in
/-- Off-column source support makes the two original total maps mutual inverses. -/
def zeroColumnTotalComponentIso (n : ℤ) : (M.X 0).X n ≅ (M.total (.down ℤ)).X n where
  hom := M.ιTotal (.down ℤ) 0 n n (zero_add n)
  inv := zeroColumnTotalProjection M n
  hom_inv_id := zeroColumn_ι_projection M n
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro i j h
    by_cases hi : i = 0
    · subst i
      have hj : j = n := by
        change 0 + j = n at h
        simpa only [zero_add] using h
      subst j
      simp only [← Category.assoc, zeroColumn_ι_projection, Category.id_comp, Category.comp_id]
    · exact (hcol i hi j).eq_of_src _ _

include hcol in
/-- The original vertical differential is the total differential on column zero. -/
theorem zeroColumn_ι_d (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    M.ιTotal (.down ℤ) 0 i i (zero_add i) ≫ (M.total (.down ℤ)).d i j =
      (M.X 0).d i j ≫ M.ιTotal (.down ℤ) 0 j j (zero_add j) := by
  change M.ιTotal (.down ℤ) 0 i i (zero_add i) ≫
      (M.D₁ (.down ℤ) i j + M.D₂ (.down ℤ) i j) = _
  rw [Preadditive.comp_add, M.ι_D₁, M.ι_D₂]
  rw [M.d₁_eq' (.down ℤ) (show (ComplexShape.down ℤ).Rel 0 (-1) from by decide) i j]
  have hz : (M.d 0 (-1)).f i = 0 := (hcol (-1) (by decide) i).eq_of_tgt _ _
  rw [hz, zero_comp, smul_zero, zero_add]
  rw [M.d₂_eq (.down ℤ) 0 hij j (zero_add j)]
  change (ComplexShape.down ℤ).ε 0 •
      ((M.X 0).d i j ≫ M.ιTotal (.down ℤ) 0 j j (zero_add j)) = _
  simp only [ComplexShape.ε_zero, one_smul]

include hcol in
/-- The original column is the actual native integer total, with the same differential. -/
def zeroColumnTotalIso : M.X 0 ≅ M.total (.down ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (zeroColumnTotalComponentIso M hcol) (by
    intro i j hij
    exact zeroColumn_ι_d M hcol i j hij)

omit [M.HasTotal (.down ℤ)] in
include hcol in
/-- Every flipped source row has zero differential by the same original column support. -/
theorem zeroColumn_horizontal_d_zero (r i j : ℤ) : (M.flip.X r).d i j = 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact (M.flip.X r).shape 0 0 (by decide)
    · exact (hcol j hj r).eq_of_tgt _ _
  · exact (hcol i hi r).eq_of_src _ _

omit [M.HasTotal (.down ℤ)] in
include hcol in
/-- The original horizontal-homology row is the same native column complex. -/
def zeroColumnHomologyRowIso :
    ((homologyFunctor C (.down ℤ) 0).mapHomologicalComplex (.down ℤ)).obj M.flip ≅ M.X 0 :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => zeroDifferentialHomologyIso (M.flip.X r) 0
      (zeroColumn_horizontal_d_zero M hcol r)) (by
    intro i j hij
    exact (zeroDifferentialHomologyIso_naturality (M.flip.d i j) 0
      (zeroColumn_horizontal_d_zero M hcol i)
      (zeroColumn_horizontal_d_zero M hcol j)).symm)

include hcol in
/-- The actual native total computes the original horizontal-homology row at degree zero. -/
def zeroColumnTotalHomologyRowIso : M.total (.down ℤ) ≅
    ((homologyFunctor C (.down ℤ) 0).mapHomologicalComplex (.down ℤ)).obj M.flip :=
  (zeroColumnTotalIso M hcol).symm ≪≫ (zeroColumnHomologyRowIso M hcol).symm

end HomologicalComplex₂
