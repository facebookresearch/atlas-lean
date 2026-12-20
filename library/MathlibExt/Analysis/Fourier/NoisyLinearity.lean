/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic spectrum of a noisy three-query test

Use the existing sign cube and its normalized Walsh coefficients. The noise parameter here
is the flip probability, not the correlation parameter of `boolNoiseOp`.
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

variable {n : ℕ}

private noncomputable def flipMass (p : ℝ) (v z : BoolCube n) : ℝ :=
  ∏ i, if z i = v i then 1 - p else p

private theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (v z : BoolCube n) :
    0 ≤ flipMass p v z := Finset.prod_nonneg fun _ _ => by split <;> linarith

private theorem mass_sum (p : ℝ) (v : BoolCube n) : ∑ z, flipMass p v z = 1 := by
  unfold flipMass
  rw [← Fintype.prod_sum (fun i b => if b = v i then 1 - p else p)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases v i <;> simp

private theorem average_flips (p : ℝ) (v : BoolCube n) (f : BoolCube n → ℝ) :
    ∑ z, flipMass p v z * f z = boolNoiseOp (1 - 2 * p) f v := by
  unfold flipMass boolNoiseOp
  apply Finset.sum_congr rfl; intro z _
  congr 1
  apply Finset.prod_congr rfl; intro i _
  cases v i <;> cases z i <;> simp <;> ring

/-- **Three queries with independent coordinate flips.**
Let $f$ assign a real number to each point of the $n$-dimensional sign cube and take
$0\le p\le1$. Sample $x$ and $y$ independently and uniformly. Starting from their coordinatewise
product, flip each coordinate independently with probability $p$ to obtain $z$. Accept when
$f(x)f(y)=f(z)$. The expression sums the indicator using the product of the individual keep
and flip probabilities; on this cube a true bit denotes $+1$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §19.3, Lemma 19.12, p. 392,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the sign-valued test at small positive
noise. The acceptance expression here allows real tables and all flip probabilities. -/
@[no_expose] noncomputable def noisyLinearityAccept (p : Set.Icc (0 : ℝ) 1)
    (f : BoolCube n → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, ∑ z, flipMass p (cubeMul x y) z * if f x * f y = f z then 1 else 0

/-- **The noisy acceptance bias is a weighted cubic Walsh moment.**
Suppose $f$ takes only the two real signs on the $n$-dimensional sign cube. Choose two independent
uniform query points and independently flip coordinates of their product at rate $p\in[0,1]$
for the third query. Twice the probability of multiplicative agreement minus one is the sum of
$\widehat f(S)^3(1-2p)^{|S|}$ over coordinate sets $S$, using uniform Walsh normalization.
This includes the two deterministic noise endpoints and the zero-dimensional cube.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §19.3, Lemma 19.12, p. 392,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The lemma gives a lower bound at small
positive noise; the exact identity
for every $p\in[0,1]$ is proved here. -/
theorem noisyLinearity_cubic (p : Set.Icc (0 : ℝ) 1) {f : BoolCube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S, boolFourierCoeff n f S ^ 3 * (1 - 2 * (p : ℝ)) ^ S.card =
      2 * noisyLinearityAccept p f - 1 := by
  let g := boolNoiseOp (1 - 2 * (p : ℝ)) f
  have cond (x y : BoolCube n) :
      (∑ z, flipMass p (cubeMul x y) z * if f x * f y = f z then 1 else 0) =
        1 / 2 + (1 / 2) * (f x * (f y * g (cubeMul x y))) := by
    have term (z : BoolCube n) :
        flipMass p (cubeMul x y) z * (if f x * f y = f z then 1 else 0) =
          (1 / 2) * flipMass p (cubeMul x y) z +
          ((1 / 2) * f x * f y) * (flipMass p (cubeMul x y) z * f z) := by
      rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> rcases hf z with hz | hz <;>
        rw [hx, hy, hz] <;> norm_num <;> ring
    simp_rw [term, Finset.sum_add_distrib, ← Finset.mul_sum, mass_sum, average_flips]
    dsimp [g]; ring
  have spec : (𝔼 x, f x * boolConv f g x) =
      ∑ S, boolFourierCoeff n f S ^ 3 * (1 - 2 * (p : ℝ)) ^ S.card := by
    rw [expect_mul_eq_sum_boolFourierCoeff_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [boolFourierCoeff_boolConv, boolFourierCoeff_boolNoiseOp]; ring
  rw [← spec, noisyLinearityAccept]
  simp_rw [cond, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  unfold boolConv; ring

/-- **Acceptance above one half bounds the noisy cubic Walsh sum from below.** For a function
with values $+1$ or $-1$ on a finite sign cube, choose two independent uniform points and flip
each coordinate of their product independently with probability $p\in[0,1]$. If their output
product agrees with the third output with probability at least $1/2+e$ for a real $e$, then
$\sum_S \widehat f(S)^3(1-2p)^{|S|}\ge2e$, where the coefficients use uniform averaging.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §19.3.3, Lemma 19.12, p. 392,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for small positive noise and acceptance exactly $1/2+e$;
the bound for every $p\in[0,1]$ and acceptance at least $1/2+e$ is proved here. -/
theorem le_noisyLinearity_cubic_of_acceptance (p : Set.Icc (0 : ℝ) 1) {f : BoolCube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) {e : ℝ} (he : 1 / 2 + e ≤ noisyLinearityAccept p f) :
    2 * e ≤ ∑ S, boolFourierCoeff n f S ^ 3 * (1 - 2 * (p : ℝ)) ^ S.card := by
  rw [noisyLinearity_cubic p hf]; linarith

end BooleanCube
