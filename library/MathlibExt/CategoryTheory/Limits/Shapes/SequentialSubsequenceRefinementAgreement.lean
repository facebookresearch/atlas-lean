/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementHomotopy
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Refinement agreement on actual limits and original lim-one cokernels

The two finite homotopy equations force the original lim-one maps to agree
under refinement. The actual limit maps agree by their original cone legs.
The same finite map gives native ShortComplex.Homotopy objects on the original
limit-product and product-cokernel diagrams, with no replacement complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Actual limit maps agree under a monotone index refinement.**
For a tower $A$ and monotone $r\le s$, with the actual limits of $A,r^*A,s^*A$,
$\operatorname{pre}_s;\lim(\beta_{s,r})=\operatorname{pre}_r$.
The equality is the original cone equation at the bonding map $r(n)\le s(n)$.

Source: derived here.
-/
@[reassoc]
theorem limitRestriction_refinement (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] [HasLimit (hs.functor.op ⋙ A)] :
    limit.pre A hs.functor.op ≫ limMap (towerRefinement A r s hr hs h) =
      limit.pre A hr.functor.op := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limMap_π, ← Category.assoc, limit.pre_π, limit.pre_π]
  change limit.π A (op (s n.unop)) ≫ A.map (homOfLE (h n.unop)).op =
    limit.π A (op (r n.unop))
  exact limit.w A (homOfLE (h n.unop)).op

/-- **Original lim-one maps agree under a monotone index refinement.**
For $A,r\le s$ and cokernels in $C$,
$\lambda_s;\operatorname{lim}^1(\beta_{s,r})=\lambda_r$.
The finite homotopy kills the difference after the original target cokernel
projection. Neither cofinality nor exactness of countable products is a premise.

Source: derived here.
-/
@[reassoc]
theorem limOneRestriction_refinement (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) [HasCokernels C] :
    limOneRestriction s hs A ≫ sequentialLimOneMap (towerRefinement A r s hr hs h) =
      limOneRestriction r hr A := by
  have hz : (defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h) -
      defectRestriction r hr A) ≫ sequentialLimOneπ (hr.functor.op ⋙ A) = 0 := by
    rw [← refinementHomotopy_right, Category.assoc,
      sequentialDifference_comp_limOneπ, comp_zero]
  rw [Preadditive.sub_comp] at hz
  have he := sub_eq_zero.mp hz
  apply (cancel_epi (sequentialLimOneπ A)).1
  calc
    sequentialLimOneπ A ≫ (limOneRestriction s hs A ≫
        sequentialLimOneMap (towerRefinement A r s hr hs h)) =
      (defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h)) ≫
        sequentialLimOneπ (hr.functor.op ⋙ A) := by
      rw [← Category.assoc, limOneRestriction_projection, Category.assoc,
        sequentialLimOneπ_comp_map, ← Category.assoc]
    _ = defectRestriction r hr A ≫ sequentialLimOneπ (hr.functor.op ⋙ A) := he
    _ = sequentialLimOneπ A ≫ limOneRestriction r hr A :=
      (limOneRestriction_projection r hr A).symm

/-- **Native homotopy of the original actual-limit short-complex maps.**
For $A,r\le s$ and the actual limits, the s-comparison transported by
$(\lim\beta_{s,r},P\beta_{s,r},P\beta_{s,r})$ is natively homotopic to the
r-comparison on $\lim A\to P_A\xrightarrow{D_A}P_A$.
The native homotopy has $h_0=h_1=h_3=0$ and $h_2=H_{s,r}$.

Source: derived here.
-/
def limitShortComplexRefinementHomotopy (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] [HasLimit (hs.functor.op ⋙ A)] :
    ShortComplex.Homotopy
      (limitShortComplexRestriction s hs A ≫
        ShortComplex.homMk (limMap (towerRefinement A r s hr hs h))
          (sequentialProductMap (towerRefinement A r s hr hs h))
          (sequentialProductMap (towerRefinement A r s hr hs h))
          (sequentialLimitToProduct_naturality (towerRefinement A r s hr hs h)).symm
          (sequentialDifference_naturality (towerRefinement A r s hr hs h)))
      (limitShortComplexRestriction r hr A) where
  h₀ := 0
  h₀_f := zero_comp
  h₁ := 0
  h₂ := refinementHomotopy A r s hr hs h
  h₃ := 0
  g_h₃ := comp_zero
  comm₁ := by
    change limit.pre A hs.functor.op ≫ limMap (towerRefinement A r s hr hs h) =
      sequentialLimitToProduct A ≫ 0 + 0 + limit.pre A hr.functor.op
    simpa only [comp_zero, zero_add] using limitRestriction_refinement A r s hr hs h
  comm₂ := by
    change productRestriction hs.functor.op A ≫
      sequentialProductMap (towerRefinement A r s hr hs h) =
      sequentialDifference A ≫ refinementHomotopy A r s hr hs h +
        0 ≫ sequentialLimitToProduct (hr.functor.op ⋙ A) + productRestriction hr.functor.op A
    simpa only [zero_comp, add_zero] using
      (sub_eq_iff_eq_add.mp (refinementHomotopy_left A r s hr hs h).symm)
  comm₃ := by
    change defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h) =
      0 + refinementHomotopy A r s hr hs h ≫ sequentialDifference (hr.functor.op ⋙ A) +
        defectRestriction r hr A
    simpa only [zero_add] using
      (sub_eq_iff_eq_add.mp (refinementHomotopy_right A r s hr hs h).symm)

/-- **Native homotopy of the original product-cokernel short-complex maps.**
For $A,r\le s$ and cokernels in $C$, the s-comparison transported by
$(P\beta_{s,r},P\beta_{s,r},\operatorname{lim}^1\beta_{s,r})$ is natively
homotopic to the r-comparison on $P_A\xrightarrow{D_A}P_A\to\operatorname{lim}^1A$.
The native homotopy has $h_0=h_2=h_3=0$ and $h_1=H_{s,r}$.

Source: derived here.
-/
def cokernelShortComplexRefinementHomotopy (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) [HasCokernels C] :
    ShortComplex.Homotopy
      (cokernelShortComplexRestriction s hs A ≫
        ShortComplex.homMk (sequentialProductMap (towerRefinement A r s hr hs h))
          (sequentialProductMap (towerRefinement A r s hr hs h))
          (sequentialLimOneMap (towerRefinement A r s hr hs h))
          (sequentialDifference_naturality (towerRefinement A r s hr hs h))
          (sequentialLimOneπ_comp_map (towerRefinement A r s hr hs h)).symm)
      (cokernelShortComplexRestriction r hr A) where
  h₀ := 0
  h₀_f := zero_comp
  h₁ := refinementHomotopy A r s hr hs h
  h₂ := 0
  h₃ := 0
  g_h₃ := comp_zero
  comm₁ := by
    change productRestriction hs.functor.op A ≫
      sequentialProductMap (towerRefinement A r s hr hs h) =
      sequentialDifference A ≫ refinementHomotopy A r s hr hs h +
        0 + productRestriction hr.functor.op A
    simpa only [add_zero] using
      (sub_eq_iff_eq_add.mp (refinementHomotopy_left A r s hr hs h).symm)
  comm₂ := by
    change defectRestriction s hs A ≫ sequentialProductMap (towerRefinement A r s hr hs h) =
      sequentialLimOneπ A ≫ 0 + refinementHomotopy A r s hr hs h ≫
        sequentialDifference (hr.functor.op ⋙ A) + defectRestriction r hr A
    simpa only [comp_zero, zero_add] using
      (sub_eq_iff_eq_add.mp (refinementHomotopy_right A r s hr hs h).symm)
  comm₃ := by
    change limOneRestriction s hs A ≫ sequentialLimOneMap (towerRefinement A r s hr hs h) =
      0 + 0 ≫ sequentialLimOneπ (hr.functor.op ⋙ A) + limOneRestriction r hr A
    simpa only [zero_comp, zero_add] using limOneRestriction_refinement A r s hr hs h

end CategoryTheory.Limits.SequentialSubsequence
