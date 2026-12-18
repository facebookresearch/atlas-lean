/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementCoefficients
public import MathlibExtTest.CategoryTheory.Limits.Shapes.SequentialSubsequenceIntegerTests
public import MathlibExtTest.CategoryTheory.Limits.Shapes.SequentialSubsequenceModFourTests
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero integer and nonmonic mod-four refinement homotopy controls

Even indices refine triple indices. The actual signed finite homotopy reads
negative one on the original integer unit diagonal at stage one. It is therefore
nonzero. The same actual map over mod four reads three and commutes with the
original genuinely nonmonic scalar-two coefficient transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence
open MathlibExtTest.SequentialSubsequenceInteger

namespace MathlibExtTest.SequentialRefinementHomotopyControls

/-- **Original even-to-triple refinement inequality.**
For every $n\in\mathbb N$, $2n\le3n$ for the original even and triple index maps.
The inequality does not identify either sparse index map with the identity.

Source: derived here.
-/
theorem even_le_triple : ∀ n, evenIndex n ≤ tripleIndex n := by
  intro n
  dsimp [evenIndex, tripleIndex]
  omega

/-- **The actual integer refinement homotopy reads negative identity.**
For the original integer constant tower $T$, let $r(n)=2n$, $s(n)=3n$ and
$H=H_{s,r}$. Then $\Delta_Z;H;\pi_1=-\mathrm{id}_Z$.
The finite interval from $2$ to $3$ has the required negative homotopy sign.

Source: derived here.
-/
theorem integer_homotopy_unit :
    constantDiagonal Z ≫ refinementHomotopy T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1 =
        -(𝟙 Z) := by
  simpa [evenIndex, tripleIndex] using
    constantDiagonal_refinementHomotopy Z evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple 1

/-- **The actual integer homotopy has nonzero unit value.**
For the same original $T,r,s,H$, $(\Delta_Z;H;\pi_1)(1)=-1$ in $\mathbb Z$.

Source: derived here.
-/
theorem integer_homotopy_value :
    (constantDiagonal Z ≫ refinementHomotopy T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1) (1 : ℤ) = -1 := by
  simpa only [integer_homotopy_unit] using (by rfl : (-(𝟙 Z) : Z ⟶ Z) (1 : ℤ) = -1)

/-- **The original integer refinement homotopy is genuinely nonzero.**
The actual map $H_{3n,2n}:P_T\to P_{2n^*T}$ is nonzero, witnessed by the
original unit diagonal and first selected coordinate with value $-1\ne0$.

Source: derived here.
-/
theorem integer_homotopy_nonzero :
    refinementHomotopy T evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple ≠ 0 := by
  intro h
  have hv := congrArg (fun f => (constantDiagonal Z ≫ f ≫
    Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1) (1 : ℤ)) h
  have hz : (constantDiagonal Z ≫ (0 : sequentialProduct T ⟶
      sequentialProduct (evenIndex_monotone.functor.op ⋙ T)) ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1) (1 : ℤ) = 0 := by
    have hm : constantDiagonal Z ≫ (0 : sequentialProduct T ⟶
        sequentialProduct (evenIndex_monotone.functor.op ⋙ T)) ≫
        Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙ T).obj (op n)) 1 =
      (0 : Z ⟶ Z) := by
      simp only [comp_zero, zero_comp]
    exact congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) hm
  exact (by decide : (-1 : ℤ) ≠ 0) ((integer_homotopy_value.symm.trans hv).trans hz)

/-- **Actual integer limit maps agree for even and triple refinements.**
For the native constant tower $T$, the original chosen limits satisfy
$\operatorname{pre}_{3n};\lim\beta_{3n,2n}=\operatorname{pre}_{2n}$.
The source and all target objects are the original limits in AddCommGrpCat.

Source: derived here.
-/
theorem integer_limit_refinement :
    limit.pre T tripleIndex_monotone.functor.op ≫
      limMap (towerRefinement T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple) =
      limit.pre T evenIndex_monotone.functor.op :=
  limitRestriction_refinement T evenIndex tripleIndex
    evenIndex_monotone tripleIndex_monotone even_le_triple

/-- **Actual integer lim-one maps agree for even and triple refinements.**
For the same original $T$, the actual Roos cokernel maps satisfy
$\lambda_{3n};\operatorname{lim}^1\beta_{3n,2n}=\lambda_{2n}$.
This is the finite homotopy consequence on the original cokernel quotients.

Source: derived here.
-/
theorem integer_limOne_refinement :
    limOneRestriction tripleIndex tripleIndex_monotone T ≫
      sequentialLimOneMap (towerRefinement T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple) =
      limOneRestriction evenIndex evenIndex_monotone T :=
  limOneRestriction_refinement T evenIndex tripleIndex
    evenIndex_monotone tripleIndex_monotone even_le_triple

/-- **Actual mod-four refinement homotopy retains the negative identity sign.**
For $M=\mathbb Z/4$, its native constant tower $T_M$ and $r=2n\le s=3n$,
$\Delta_M;H_{s,r};\pi_1=-\mathrm{id}_M$, which evaluates to $3$ at the unit.

Source: derived here.
-/
theorem modFour_homotopy_unit :
    constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1 = -(𝟙 SequentialSubsequenceModFour.M) := by
  simpa [evenIndex, tripleIndex] using
    constantDiagonal_refinementHomotopy SequentialSubsequenceModFour.M evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple 1

/-- **The actual mod-four unit homotopy reader is three.**
For the same native mod-four tower, $(\Delta_M;H_{3n,2n};\pi_1)(1)=3$ in $M$.

Source: derived here.
-/
theorem modFour_homotopy_value :
    (constantDiagonal SequentialSubsequenceModFour.M ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      Pi.π (fun n : ℕ => (evenIndex_monotone.functor.op ⋙
        SequentialSubsequenceModFour.T).obj (op n)) 1) (1 : ZMod 4) = 3 := by
  simpa only [modFour_homotopy_unit] using
    (by decide : (-(𝟙 SequentialSubsequenceModFour.M) : SequentialSubsequenceModFour.M ⟶
      SequentialSubsequenceModFour.M) (1 : ZMod 4) = 3)

/-- **The actual nonmonic coefficient commutes with the signed refinement homotopy.**
For the original scalar-two tower coefficient $\alpha$ on $M=\mathbb Z/4$,
$P(\alpha);H_{3n,2n}=H_{3n,2n};P(2n^*\alpha)$, while $\tau_2$ is not monic.
The actual coefficient is retained without an invertibility or monicity premise.

Source: derived here.
-/
theorem modFour_nonmonic_coefficient_homotopy :
    ¬ Mono SequentialSubsequenceModFour.scalarTwo ∧
    sequentialProductMap SequentialSubsequenceModFour.coefficient ≫
      refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
        evenIndex_monotone tripleIndex_monotone even_le_triple =
    refinementHomotopy SequentialSubsequenceModFour.T evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple ≫
      sequentialProductMap (Functor.whiskerLeft evenIndex_monotone.functor.op
        SequentialSubsequenceModFour.coefficient) :=
  ⟨SequentialSubsequenceModFour.scalarTwo_not_mono,
    refinementHomotopy_naturality SequentialSubsequenceModFour.coefficient evenIndex tripleIndex
      evenIndex_monotone tripleIndex_monotone even_le_triple⟩

end MathlibExtTest.SequentialRefinementHomotopyControls
