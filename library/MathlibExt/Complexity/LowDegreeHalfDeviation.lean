/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BonamiLemma
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real

/-- **A low-degree score deviates by more than half a standard deviation.**
Let $f$ be a nonconstant real score on $n$ independent fair bits. Suppose every nonzero
parity coefficient uses at most $k$ coordinates. If $\mu$ and $\sigma$ are its mean and
standard deviation under the uniform law, the fraction of inputs with
$|f-\mu|>\sigma/2$ is at least $9^{1-k}/16$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 9.7, pp. 251–252. -/
theorem low_degree_half_deviation {n k : ℕ} (f : BoolCube n → ℝ) (deg : MultilinearDegreeLE n f k)
    (nc : ∃ x y, f x ≠ f y) :
    let μ := 𝔼 x,f x
    let v := 𝔼 x,(f x-μ)^2
    9/(16*(9:ℝ)^k) ≤ 𝔼 x, if sqrt v/2 < |f x-μ| then (1:ℝ) else 0 := by
  classical
  intro μ v; let g x := f x-μ
  have hv : 0<v := by
    by_contra! h; have z := le_antisymm h (expect_nonneg (s := univ) fun x _ => sq_nonneg (g x))
    have all x : f x=μ := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      ((expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ => sq_nonneg (g x))).mp z x (mem_univ _)))
    obtain ⟨x,y,ne⟩ := nc; exact ne ((all x).trans (all y).symm)
  have gd : MultilinearDegreeLE n g k := by
    intro S hs; change boolFourierCoeff n (fun x => f x-μ) S=0
    have ne : S≠∅ := by rintro rfl; simp at hs
    rw [boolFourierCoeff_sub f (fun _ => μ),deg S hs,boolFourierCoeff_const]; simp [ne]
  let I x : ℝ := if sqrt v/2 < |g x| then 1 else 0
  have upper x : g x^2 ≤ v/4 + g x^2*I x := by
    dsimp only [I]; split_ifs with h
    · linarith
    · have lo := le_of_not_gt h
      nlinarith [sq_abs (g x),sq_sqrt hv.le,mul_nonneg (sub_nonneg.mpr lo)
        (show 0≤sqrt v/2+|g x| by positivity)]
  have t := expect_le_expect (s := univ) (fun x _ => upper x)
  rw [expect_add_distrib,Fintype.expect_const] at t; change v≤_ at t
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x => g x^2) I
  have Ii x : I x^2=I x := by dsimp [I]; split <;> norm_num
  simp only [Ii, ← pow_mul,Nat.reduceMul] at cs
  have h4 : (𝔼 x, g x^4) ≤ 9^k*v^2 := bonami_lemma g gd
  have ip : 0 ≤ 𝔼 x,I x := expect_nonneg fun x _ => by dsimp [I]; split <;> norm_num
  have high : 3*v/4 ≤ 𝔼 x,g x^2*I x := by linarith
  have bound := (pow_le_pow_left₀ (show 0≤3*v/4 by positivity) high 2).trans
    (cs.trans (mul_le_mul_of_nonneg_right h4 ip))
  change _ ≤ 𝔼 x,I x; apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left (a := v^2) _ (sq_pos_of_pos hv); nlinarith only [bound]

end BooleanCube
