/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Combinatorics.OddFunctionsFourierWeight
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fourier support of functions that change sign at the antipode -/

@[expose] public section

namespace BooleanCube

variable {n : ℕ}

private def flipAll : BoolCube n ≃ BoolCube n where
  toFun x := fun i => !(x i)
  invFun x := fun i => !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem chi_flip (S : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S (fun i => !(x i)) = (-1) ^ S.card * cubeChi n S x := by
  have neg (b : Bool) : cubeVal (!b) = (-1) * cubeVal b := by cases b <;> simp
  simp only [cubeChi, neg, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Fourier coefficients after flipping every coordinate.** For a real function $f$ on the
$n$-dimensional sign cube and a subset $S$ of coordinate positions, replacing $f(x)$ by
$f(-x)$ multiplies its uniform Walsh coefficient at $S$ by $(-1)^{|S|}$. Here Boolean true
represents $+1$, false represents $-1$, and $-x$ flips all bits at once.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, proof of Lemma 19.15, pp. 393–394,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the parity of the character in the
antipodal-pair argument. The coefficient transformation for arbitrary real values is proved here. -/
theorem coeff_flip_all (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f (fun i => !(x i))) S = (-1)^S.card * boolFourierCoeff n f S := by
  let e := @flipAll n
  have inv (x : BoolCube n) : e (e x) = x := by funext i; simp [e, flipAll]
  have swap : (∑ x, f (e x) * cubeChi n S x) = ∑ x, f x * cubeChi n S (e x) := by
    simpa only [inv] using (e.sum_comp (fun x => f x * cubeChi n S (e x)))
  change (∑ x, f (e x) * cubeChi n S x) / _ = _
  rw [swap]; unfold boolFourierCoeff
  change (∑ x, f x * cubeChi n S (fun i => !(x i))) / _ = _
  simp_rw [chi_flip]; rw [← mul_div_assoc, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intros; ring

/-- **Antipodal sign change is equivalent to odd Fourier support.** Let $f$ be real-valued on
$n$ Boolean coordinates, identified with signs. The identity $f(-x)=-f(x)$ holds at every
point precisely when every normalized Walsh coefficient indexed by an even-sized coordinate
set is zero. Each coefficient is the uniform average of $f$ times the product of the signs
at the positions in that set.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 19.14 and Lemma 19.15, pp. 393–394,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the forward implication on
sign-valued functions. The converse and real-valued formulation are proved here. -/
theorem antipodal_iff_odd_support (f : BoolCube n → ℝ) :
    (∀ x : BoolCube n, f (fun i => !(x i)) = -f x) ↔
      ∀ S : Finset (Fin n), Even S.card → boolFourierCoeff n f S = 0 := by
  constructor
  · intro h S he
    have ht := coeff_flip_all f S
    rw [he.neg_one_pow, one_mul] at ht
    have hn : boolFourierCoeff n (fun x => f (fun i => !(x i))) S = -boolFourierCoeff n f S := by
      simp [boolFourierCoeff, h, Finset.sum_neg_distrib, neg_div]
    linarith
  · intro h x
    rw [← sum_boolFourierCoeff_mul_cubeChi f (fun i => !(x i)),
      ← sum_boolFourierCoeff_mul_cubeChi f x,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro S _
    rw [chi_flip]
    rcases Nat.even_or_odd S.card with he | ho
    · simp [h S he]
    · rw [ho.neg_one_pow]; ring

/-- **A folded sign table has no nonzero even Fourier mode.** For a Boolean table on $n$ bits,
interpret true and false as $+1$ and $-1$. Assume that complementing all input bits complements
the output bit. If the normalized Walsh coefficient at a coordinate set $S$ is nonzero, then
$|S|$ is odd. The coefficient is the uniform mean of the output sign times the product of the
input signs indexed by $S$. This is a corollary of the vanishing of even-size coefficients of
odd real functions (by `BooleanCube.odd_fourier_weight_and_noise_stability`).

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Lemma 19.15, pp. 393–394,
<https://theory.cs.princeton.edu/complexity/book.pdf>. -/
theorem odd_of_bifolded_nonzero {g : BoolCube n → Bool}
    (h : ∀ x, g (fun i => !(x i)) = !(g x)) {S : Finset (Fin n)}
    (hne : boolFourierCoeff n (fun x => cubeVal (g x)) S ≠ 0) : Odd S.card := by
  rcases Nat.even_or_odd S.card with he | ho
  · refine absurd ((odd_fourier_weight_and_noise_stability n _ fun x => ?_).1 S he) hne
    rw [h]; cases g x <;> simp
  · exact ho

end BooleanCube
