/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Filter
open scoped Topology
private lemma quadratic {A B C : ℝ} : (∀ x y : ℝ, 0 ≤ A*x^2+B*x*y+C*y^2) ↔
    0 ≤ A ∧ 0 ≤ C ∧ B^2 ≤ 4*A*C := by
  constructor
  · intro h; have D := discrim_le_zero (a := A) (b := B) (c := C) (fun x => by
      simpa [sq] using h x 1)
    exact ⟨by simpa using h 1 0,by simpa using h 0 1,by simpa [discrim,sub_nonpos,sq] using D⟩
  · rintro ⟨a,c,b⟩ x y; by_cases z : A=0
    · subst A; have : B=0 := by nlinarith [sq_nonneg B]
      simp [this,mul_nonneg c (sq_nonneg y)]
    · apply nonneg_of_mul_nonneg_right (a := 4*A) _ (by positivity)
      nlinarith only [sq_nonneg (2*A*x+B*y),mul_nonneg (sub_nonneg.mpr b) (sq_nonneg y)]

/-- **A moment criterion for allowed noise in affine fourth-moment tests.**
Let $X$ be a real input drawn from a finite nonempty uniform seed set, with mean zero
and second moment one. Write $s=\mathbb E X^3$ and $t=\mathbb E X^4$. For any real
multiplier $r$, all affine tests satisfy $\mathbb E(a+rbX)^4\le(a^2+b^2)^2$ if and only
if $A=2-6r^2$ and $C=1-r^4t$ are nonnegative and $(4r^3s)^2\le4AC$. In particular, if
the third moment vanishes, only $3r^2\le1$ and $r^4t\le1$ are needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Proposition 10.12, p. 289, and the polynomial comparison in Proposition
9.16, p. 257. The book gives the symmetric-input criterion and a polynomial comparison for a
fair bit. The criterion using a possibly nonzero third moment and either sign of the multiplier
is proved here. -/
theorem quartic_noise_criterion {R : Type*} [Fintype R] [Nonempty R] (X : R → ℝ)
    (center : (𝔼 i, X i) = 0) (unit : (𝔼 i, X i ^ 2) = 1) (r : ℝ) :
    let s := 𝔼 i, X i ^ 3
    let t := 𝔼 i, X i ^ 4
    let good := ∀ a b : ℝ, (𝔼 i, (a+r*b*X i)^4) ≤ (a^2+b^2)^2
    (good ↔ 0 ≤ 2-6*r^2 ∧ 0 ≤ 1-r^4*t ∧ (4*r^3*s)^2 ≤ 4*(2-6*r^2)*(1-r^4*t)) ∧
      (s=0 → (good ↔ 3*r^2≤1 ∧ r^4*t≤1)) := by
  intro s t good
  let A := 2-6*r^2; let B := -(4*r^3*s); let C := 1-r^4*t
  have id (a b : ℝ) : (a^2+b^2)^2 - (𝔼 i,(a+r*b*X i)^4) = b^2*(A*a^2+B*a*b+C*b^2) := by
    have expand i : (a+r*b*X i)^4 = a^4+(4*a^3*r*b)*X i+(6*a^2*r^2*b^2)*(X i)^2+
        (4*a*r^3*b^3)*(X i)^3+(r^4*b^4)*(X i)^4 := by ring
    simp only [expand,expect_add_distrib,Fintype.expect_const, ← mul_expect,center,unit,s,t,A,B,C]
    ring
  have iffQ : good ↔ ∀ a b : ℝ, 0≤A*a^2+B*a*b+C*b^2 := by
    constructor
    · intro h a b
      have inn x y (nz : y≠0) :=
        nonneg_of_mul_nonneg_right ((id x y) ▸ sub_nonneg.mpr (h x y)) (sq_pos_of_ne_zero nz)
      by_cases nz : b=0
      · subst b
        apply ge_of_tendsto (f := fun z : ℝ => A*a^2+B*a*z+C*z^2) (x := 𝓝[>] (0:ℝ))
          ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with z hz using inn a z (ne_of_gt hz)
      · exact inn a b nz
    · intro h a b; have e := mul_nonneg (sq_nonneg b) (h a b); rw [← id] at e; linarith
  have e := iffQ.trans quadratic
  have ans : good ↔ 0 ≤ A ∧ 0 ≤ C ∧ (4*r^3*s)^2 ≤ 4*A*C := by simpa [B] using e
  refine ⟨ans,?_⟩; intro zero; rw [ans,zero]
  simp only [mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  dsimp only [A,C]; constructor
  · rintro ⟨a,c,_⟩; exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,c⟩; have aa : 0≤2-6*r^2 := by linarith
    have cc : 0≤1-r^4*t := by linarith
    exact ⟨aa,cc,mul_nonneg (mul_nonneg (by norm_num) aa) cc⟩

end MathlibExt.Complexity
