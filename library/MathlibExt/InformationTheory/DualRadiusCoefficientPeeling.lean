/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Two-radius coefficient autocorrelation scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomials as messages. The two weighted correlation
measurements and signed-coefficient inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DualRadiusCoefficientPeeling
open Finset

/-- **Weighted autocorrelation on a coefficient diagonal.**
For $0\le k\le d$, the diagonal of a word with coefficients $a_0,\ldots,a_d$ has $k+1$
coefficient products. Along lag $d-k$ multiply the term
beginning at $i$ by $w^i$. For evaluations on a circle of radius $r$ this is the
lag coefficient of the squared amplitude, with the fixed lag factor removed and
$w=r^2$. Only the finite real coefficient sums are used here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials through evaluations. The radially
weighted coefficient-diagonal measurement is defined here. -/
def scan (d k : ℕ) (w : ℝ) (a : ℕ → ℝ) := ∑ i∈range (k+1),w^i*a i*a (d-k+i)

/-- **Two radial weights leave exactly a global sign for a real coefficient word.**
Read every lag of both words at weight one and at another fixed weight greater than
one. The product of the two reference endpoint coefficients must be nonzero. There
is no nonvanishing or sign assumption on the interior coefficients. The words agree
throughout the finite window or are negatives throughout; nothing outside it is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan gives polynomial evaluation codes. Reconstruction from
two complete weighted autocorrelation scans is proved here. -/
theorem fibers (d : ℕ) (a b : ℕ → ℝ) (w : ℝ) (weight : 1 < w) (live : a 0 * a d ≠ 0) :
    (∀ k≤d,scan d k 1 a=scan d k 1 b ∧ scan d k w a=scan d k w b) ↔
      (∀ i≤d,b i=a i) ∨ (∀ i≤d,b i= -a i) := by
  constructor
  · intro obs; have top : a 0*a d=b 0*b d := by simpa [scan] using (obs 0 (Nat.zero_le _)).1
    have peel k (hk : k≤d) : a 0*a (d-k)=b 0*b (d-k) ∧ a k*a d=b k*b d := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        cases k with
        | zero => simpa using And.intro top top
        | succ k =>
          let inner := fun (z : ℕ → ℝ) (u : ℝ) ↦
            ∑ j∈range k,u^(j+1)*z (j+1)*z (d-(k+1)+(j+1))
          have split z u : scan d (k+1) u z=z 0*z (d-(k+1))+inner z u+u^(k+1)*z (k+1)*z d := by
            dsimp only [scan,inner]; rw [sum_range_succ _ (k+1),sum_range_succ' _ k]
            simp only [pow_zero,one_mul,Nat.add_zero,Nat.sub_add_cancel hk]; ring
          have mid u : inner a u=inner b u := by
            apply sum_congr rfl; intro j hj; have lt := mem_range.mp hj
            let m := k-j
            have e := (ih (j+1) (by omega) (by omega)).2
            have f := (ih m (by dsimp [m]; omega) (by dsimp [m]; omega)).1
            have rel : d-(k+1)+(j+1)=d-m := by dsimp [m]; omega
            rw [rel]; have pair : a (j+1)*a (d-m)=b (j+1)*b (d-m) := by
              apply mul_right_cancel₀ live
              calc
                _ = (a (j+1)*a d)*(a 0*a (d-m)) := by ring
                _ = _ := by rw [e,f,top]; ring
            simpa only [mul_assoc] using congrArg (u^(j+1)*·) pair
          have e := (obs (k+1) hk).1; have f := (obs (k+1) hk).2
          rw [split,split,mid] at e f; simp only [one_pow,one_mul] at e
          have large : 1<w^(k+1) := one_lt_pow₀ weight (by omega)
          have back : a (k+1)*a d=b (k+1)*b d := by
            apply mul_left_cancel₀ (sub_ne_zero.mpr large.ne'); linear_combination f-e
          exact ⟨by linarith only [e,back],back⟩
    have front := (peel d le_rfl).1; rw [Nat.sub_self] at front
    have sg : (a 0-b 0)*(a 0+b 0)=0 := by linear_combination front
    have rest i (hi : i≤d) : a 0*a i=b 0*b i := by
      have z := (peel (d-i) (by omega)).1; rwa [show d-(d-i)=i by omega] at z
    rcases mul_eq_zero.mp sg with h|h
    · left; intro i hi; apply mul_left_cancel₀ (left_ne_zero_of_mul live)
      have e := rest i hi; rw [←sub_eq_zero.mp h] at e; exact e.symm
    · right; intro i hi; apply mul_left_cancel₀ (left_ne_zero_of_mul live)
      have e := rest i hi; have z : b 0= -a 0 := by linarith
      rw [z] at e; linear_combination e
  · intro h k hk; have eq (u : ℝ) : scan d k u a=scan d k u b := by
      apply sum_congr rfl; intro j hj; have le : j≤k := by simpa using hj
      rcases h with h|h <;> rw [h j (by omega),h (d-k+j) (by omega)]; ring
    exact ⟨eq 1,eq w⟩

end MathlibExt.InformationTheory.DualRadiusCoefficientPeeling
