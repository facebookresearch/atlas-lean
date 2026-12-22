/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut
public import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real StatMech.Probability

/-- **A coordinate's stable influence is bounded by a power of its flip probability.**
Let $f$ take signs on the uniform $n$-bit cube, let $i$ be a coordinate and let
$0\le r\le1$. The $r$-stable influence of $i$, obtained by summing squared Fourier
coefficients containing $i$ with weight $r^{\max\{|S|-1,0\}}$, is at most its ordinary
influence raised to $2/(1+r)$. Ordinary influence is the probability that flipping $i$
changes the output. At $r=0$ only the singleton term remains, with $0^0=1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 9.25, p. 264; Definition 2.52, p. 57. -/
theorem stable_influence_power {n} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    (∑ S : Finset (Fin n) with i ∈ S, r^(S.card-1)*boolFourierCoeff n f S^2) ≤
      boolInfluence f i ^ (2/(1+r)) := by
  classical
  let D x := cubeVal (x i)*((f x-f (flipCoord x i))/2)
  have norm : bnt_qnormPow (1+r) D = boolInfluence f i := by
    rw [bnt_qnormPow,bnt_uexp_eq_expect,boolInfluence]; apply expect_congr rfl; intro x _
    rcases sg x with a|a <;> rcases sg (flipCoord x i) with b|b <;>
      norm_num [D,a,b,abs_mul,Real.zero_rpow (show 1+r≠0 by linarith [hr.1])]
  have h := boolNoiseStab_le_bnt_qnorm_sq hr.1 hr.2 D
  rw [bnt_qnorm,norm, ← Real.rpow_mul_natCast (boolInfluence_nonneg f i)] at h
  have energy : boolNoiseStab r D = ∑ S : Finset (Fin n) with i ∈ S,
      r^(S.card-1)*boolFourierCoeff n f S^2 := by
    rw [boolNoiseStab_eq_sum,
      ← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => i ∈ S)]
    have zero : (∑ S : Finset (Fin n) with i ∈ S,r^S.card*boolFourierCoeff n D S^2)=0 := by
      apply sum_eq_zero; intro S hs; simp [D,boolFourierCoeff_coordDerivative,(mem_filter.mp hs).2]
    rw [zero,zero_add]
    apply sum_nbij' (fun S => insert i S) (fun T => T.erase i)
    · intros; simp
    · intros; simp
    · intro S hs; exact erase_insert (mem_filter.mp hs).2
    · intro S hs; exact insert_erase (mem_filter.mp hs).2
    · intro S hs; have ne := (mem_filter.mp hs).2
      simp [D,boolFourierCoeff_coordDerivative,ne]
  rw [← energy]; convert h using 2; push_cast; ring

end BooleanCube
