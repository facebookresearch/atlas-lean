/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceFiniteRoos

/-!
# Original lim-one and three-term comparison for sparse subsequences

The finite transported-defect map induces a map on the actual original Roos
cokernels. Together with native limit restriction and product restriction it
gives the two original three-term diagrams. Both maps retain characteristic
projection equations; they do not assume a quasi-isomorphism of infinite products.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original sparse-subsequence lim-one map.**
For monotone $r$, $e=r^{\mathrm{op}}$ and inverse tower $A$, with cokernels in
$C$, the actual map $\lambda_r:\operatorname{coker}D_A\to\operatorname{coker}D_{eA}$
is descended from $Q_r;\pi_{D_{eA}}$. Its annihilation equation is the
proved finite transported-defect square.

Source: derived here.
-/
def limOneRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasCokernels C] :
    sequentialLimOne A ⟶ sequentialLimOne (hr.functor.op ⋙ A) :=
  cokernel.desc (sequentialDifference A)
    (defectRestriction r hr A ≫ sequentialLimOneπ (hr.functor.op ⋙ A)) (by
      rw [← Category.assoc, difference_defectRestriction, Category.assoc,
        sequentialDifference_comp_limOneπ, comp_zero])

/-- **Original cokernel projection characteristic.**
For monotone $r$ and the original tower $A$,
$\pi_{D_A};\lambda_r=Q_r;\pi_{D_{eA}}$. This is an equality between actual
Roos cokernel projections, with no separately chosen obstruction model.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem limOneRestriction_projection (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasCokernels C] :
    sequentialLimOneπ A ≫ limOneRestriction r hr A =
      defectRestriction r hr A ≫ sequentialLimOneπ (hr.functor.op ⋙ A) := by
  exact cokernel.π_desc (sequentialDifference A) _ _

/-- **Unique map with the actual cokernel projection characteristic.**
For monotone $r$, tower $A$ and $\ell:\operatorname{lim}^1A\to\operatorname{lim}^1(eA)$,
if $\pi_{D_A};\ell=Q_r;\pi_{D_{eA}}$, then $\ell=\lambda_r$.
The source projection is epic by its native cokernel construction.

Source: derived here.
-/
theorem limOneRestriction_unique (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasCokernels C]
    (ℓ : sequentialLimOne A ⟶ sequentialLimOne (hr.functor.op ⋙ A))
    (h : sequentialLimOneπ A ≫ ℓ =
      defectRestriction r hr A ≫ sequentialLimOneπ (hr.functor.op ⋙ A)) :
    ℓ = limOneRestriction r hr A := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  exact h.trans (limOneRestriction_projection r hr A).symm

/-- **Three-term comparison on actual limit and product objects.**
For monotone $r$, tower $A$ and limits of $A,eA$, the morphism
$(\operatorname{pre}_r,R_r,Q_r)$ maps
$\lim A\to P_A\xrightarrow{D_A}P_A$ to
$\lim(eA)\to P_{eA}\xrightarrow{D_{eA}}P_{eA}$.
Both commutative squares are already proved for these original maps.

Source: derived here.
-/
def limitShortComplexRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] :
    sequentialLimitShortComplex A ⟶ sequentialLimitShortComplex (hr.functor.op ⋙ A) :=
  ShortComplex.homMk (limit.pre A hr.functor.op)
    (productRestriction hr.functor.op A) (defectRestriction r hr A)
    (limitToProduct_restriction hr.functor.op A).symm
    (difference_defectRestriction r hr A).symm

/-- **The sparse comparison retains the native actual-limit map.**
For monotone $r$ and the original tower $A$ with the two limits,
$(\operatorname{limitShortComplexRestriction}_r).\tau_1=\operatorname{limit.pre}(A,e)$.

Source: derived here.
-/
@[simp]
theorem limitShortComplexRestriction_τ₁ (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] :
    (limitShortComplexRestriction r hr A).τ₁ = limit.pre A hr.functor.op := rfl

/-- **The sparse comparison retains the actual product restriction.**
For monotone $r$ and tower $A$ with the two limits,
$(\operatorname{limitShortComplexRestriction}_r).\tau_2=R_r$.

Source: derived here.
-/
@[simp]
theorem limitShortComplexRestriction_τ₂ (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] :
    (limitShortComplexRestriction r hr A).τ₂ = productRestriction hr.functor.op A := rfl

/-- **The sparse comparison retains the finite transported-defect map.**
For monotone $r$ and tower $A$ with the two limits,
$(\operatorname{limitShortComplexRestriction}_r).\tau_3=Q_r$.

Source: derived here.
-/
@[simp]
theorem limitShortComplexRestriction_τ₃ (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasLimit A] [HasLimit (hr.functor.op ⋙ A)] :
    (limitShortComplexRestriction r hr A).τ₃ = defectRestriction r hr A := rfl

/-- **Three-term comparison on the original Roos cokernels.**
For monotone $r$, tower $A$ and cokernels in $C$, the morphism
$(R_r,Q_r,\lambda_r)$ maps the original complex
$P_A\xrightarrow{D_A}P_A\to\operatorname{lim}^1A$ to its restricted counterpart.

Source: derived here.
-/
def cokernelShortComplexRestriction (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) [HasCokernels C] :
    ShortComplex.mk (sequentialDifference A) (sequentialLimOneπ A)
      (sequentialDifference_comp_limOneπ A) ⟶
    ShortComplex.mk (sequentialDifference (hr.functor.op ⋙ A))
      (sequentialLimOneπ (hr.functor.op ⋙ A))
      (sequentialDifference_comp_limOneπ (hr.functor.op ⋙ A)) :=
  ShortComplex.homMk (productRestriction hr.functor.op A) (defectRestriction r hr A)
    (limOneRestriction r hr A) (difference_defectRestriction r hr A).symm
    (limOneRestriction_projection r hr A).symm

end CategoryTheory.Limits.SequentialSubsequence
