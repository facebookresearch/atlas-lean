/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import MathlibExt.Analysis.InnerProductSpace.DouglasLemma

/-!
# The ordinary shorted operator

Shorting a positive bounded operator to a closed subspace means taking the greatest positive
operator below it whose range is contained in the subspace. The square-root formula realizes
this greatest element even for a singular operator. The subspace used in the formula is a
preimage under the square root, not the image of the given subspace under an inverse.
-/

@[expose] public section

open ContinuousLinearMap

namespace MathlibExt.Analysis.InnerProductSpace.ShortedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- If the range of X lies in S, the same is true of its positive square root. This argument
-- uses only the C*-identity, not an inverse or a closed-range assumption on X.
private lemma sqrt_supported (S : ClosedSubmodule ℂ H) (X : H →L[ℂ] H) (hx : 0 ≤ X)
    (hs : X.range ≤ S.toSubmodule) (x : H) : (CFC.sqrt X) x ∈ S := by
  let D := CFC.sqrt X
  let Q := S.toSubmodule.starProjection
  let L := 1 - Q
  have hD : IsSelfAdjoint D := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hsq : D * D = X := CFC.sqrt_mul_sqrt_self _ hx
  have hQ : Q * X = X := ContinuousLinearMap.ext fun y ↦
    Submodule.starProjection_eq_self_iff.mpr (hs ⟨y, rfl⟩)
  have hz : L * X = 0 := by dsimp only [L]; rw [sub_mul, one_mul, hQ, sub_self]
  have hl : L * D = 0 := mul_star_self_eq_zero.mp (by
    calc L * D * star (L * D) = L * (D * D) * star L := by
           rw [star_mul, hD.star_eq]; simp only [mul_assoc]
         _ = 0 := by rw [hsq, hz, zero_mul])
  dsimp only [L] at hl
  rw [sub_mul, one_mul, sub_eq_zero] at hl
  apply Submodule.starProjection_eq_self_iff.mp
  exact DFunLike.congr_fun hl.symm x

/-- **The shorted operator is the greatest positive minorant with range in $S$.**
For a bounded positive operator $A$ on a complex Hilbert space and a closed subspace $S$, let
$B=A^{1/2}$ and $M=\{x:Bx\in S\}$. Then $BP_MB$ is the greatest, in the Löwner order, of all
bounded operators $X$ with $0\le X\le A$ and $\operatorname{ran}X\subseteq S$. Here $P_M$ is
the orthogonal projection onto $M$. The formula includes singular $A$.

Source: stated in J. Antezana, G. Corach and D. Stojanoff, *Spectral shorted operators*,
Integral Equations and Operator Theory 55 (2006), 169–188,
[DOI](https://doi.org/10.1007/s00020-005-1382-4), read in
[arXiv:math/0410573v1, p. 5](https://arxiv.org/pdf/math/0410573v1#page=5), Definition 2.1
and Theorem 2.2(4).
This is their ordinary shorting, not the spectral shorted operator. On p. 1 they credit the
definition to Krein [8] and Anderson–Trapp [2]; they introduce the collected facts of Theorem
2.2 with credits to Anderson–Trapp [2], Krein [8] and Pekarev [14], without assigning part (4)
individually. Those works were not consulted here. The paper assumes separability on p. 1;
the proof here does not require it. -/
theorem isGreatest_shortedOperator (A : H →L[ℂ] H) (hA : 0 ≤ A) (S : ClosedSubmodule ℂ H) :
    let B := CFC.sqrt A
    let M := S.comap B
    IsGreatest {X : H →L[ℂ] H | 0 ≤ X ∧ X ≤ A ∧ X.range ≤ S.toSubmodule}
      (B * M.toSubmodule.starProjection * B) := by
  intro B M
  let P := M.toSubmodule.starProjection
  have hB : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hsq : B * B = A := CFC.sqrt_mul_sqrt_self _ hA
  have hP : IsStarProjection P := isStarProjection_starProjection
  refine ⟨⟨hB.conjugate_nonneg hP.nonneg, ?_, ?_⟩, ?_⟩
  · simpa only [mul_one, hsq] using hB.conjugate_le_conjugate hP.le_one
  · rintro _ ⟨x, rfl⟩; exact M.toSubmodule.starProjection_apply_mem (B x)
  · rintro X ⟨hx, hxa, hxs⟩
    let D := CFC.sqrt X
    have hD : IsSelfAdjoint D := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have hd : D * D = X := CFC.sqrt_mul_sqrt_self _ hx
    have hm : ∀ y, ‖D.adjoint y‖ ≤ 1 * ‖B.adjoint y‖ := by
      have h : star D * D ≤ star B * B := by rw [hD.star_eq, hB.star_eq, hd, hsq]; exact hxa
      have v := (norm_map_le_norm_map_iff_le D B).mpr h
      simpa only [← star_eq_adjoint, hD.star_eq, hB.star_eq, one_mul] using v
    obtain ⟨C, he, hc⟩ := DouglasLemma.exists_factorization_of_majorization D B zero_le_one hm
    change D = B * C at he
    have hPC : P * C = C := by
      apply ContinuousLinearMap.ext; intro y
      apply Submodule.starProjection_eq_self_iff.mpr
      change (B * C) y ∈ S; rw [← he]; exact sqrt_supported S X hx hxs y
    have hC : C * star C ≤ 1 := by
      apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg C)).mp
      calc ‖C * star C‖ ≤ ‖C‖ * ‖star C‖ := norm_mul_le ..
           _ ≤ 1 := by rw [norm_star]; simpa using mul_le_mul hc hc (norm_nonneg C) zero_le_one
    have hCP : C * star C ≤ P := by
      have hh := hP.isSelfAdjoint.conjugate_le_conjugate hC
      have he' : star C * P = star C := by
        simpa only [star_mul, hP.isSelfAdjoint.star_eq] using congrArg star hPC
      simpa only [← mul_assoc P C (star C), hPC, mul_assoc C (star C) P, he', mul_one,
        hP.isIdempotentElem.eq] using hh
    have hx' : X = B * (C * star C) * B := by
      calc X = D * star D := by rw [hD.star_eq, hd]
           _ = _ := by rw [he, star_mul, hB.star_eq]; simp only [mul_assoc]
    rw [hx']; exact hB.conjugate_le_conjugate hCP

end MathlibExt.Analysis.InnerProductSpace.ShortedOperator
