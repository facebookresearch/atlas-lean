/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Sharp fourth-moment extension for five sketch signs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan asks about signed counters for the second
frequency moment. The four-moment extension problem for five decorrelated signs is derived here.
-/

public section
namespace MathlibExt.Probability.FiveCounterFourthMomentExtension
open Finset

/-- **Sign at a character of the sixteen globally unoriented five-counter patterns.**
Orient each five-sign pattern to have product positive by negating all signs if
necessary. Its first four minus indicators encode $t$ in binary and its last sign is
the product of its first four. Mask $k$ takes the product of the selected first four
signs. Masks $1,2,4,8,15$ are precisely the five leave-one-out fourth products.
This is the entry of `Matrix.WalshPerron.walsh 4` at $(t,k)$, computed over the integers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan asks about signed frequency counters. This
parity-oriented coordinate system for their even moments is defined here. -/
private def sign (t k : Fin 16) : ℤ :=
  let bit := fun (n j : ℕ) ↦ n/2^j%2
  let v := fun (j : ℕ) ↦ bit t.val j*bit k.val j
  (-1)^(v 0+v 1+v 2+v 3)

/-- **Moment readings of an unoriented five-counter law.** An atom weight is the
combined mass of the two opposite sign vectors. Splitting each mass equally gives
unbiased individual signs without changing any even product. Mask zero measures
total mass. Apart from the five fourth-product masks, the nonzero masks measure
the ten pair products, so prescribing zero there imposes pairwise decorrelation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan studies sign counters for frequency moments.
The moment transform on the unoriented atoms is defined here. -/
def moments (p : Fin 16 → ℝ) (k : Fin 16) := ∑ t,p t*(sign t k:ℝ)

/-- **Four ordered fourth moments leave exactly one interval for the fifth.**
For five unbiased signs with every off-diagonal pair moment zero, prescribe four
complementary fourth products in nonnegative increasing order $a,b,c,d$. The fifth
can be any real $e$ from $a+b+c+d-1$ to $1-(a+b+c+d)+2a$, inclusive; if the bounds
cross there is no law. For every feasible value even the unoriented atom law is
unique. The statement concerns realizability, not the number of random seed bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, signed counters, p. 76. Vadhan uses signed counters and asks for a
second-moment estimator. This sharp fourth-order extension region and its realizing law are
derived here. -/
theorem extend (a b c d e : ℝ) (sorted : 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d) :
    let m : Fin 16 → ℝ := ![1,a,b,0,c,0,0,0,d,0,0,0,0,0,0,e]
    (∃! p : Fin 16 → ℝ,(∀ i,0≤p i) ∧ moments p=m) ↔
      a+b+c+d-1≤e ∧ e≤1-(a+b+c+d)+2*a := by
  intro m
  have gram : ∀ i j : Fin 16,(∑ k,(sign i k*sign k j))=if i=j then 16 else 0 := by decide +kernel
  have inv (p : Fin 16 → ℝ) i : moments (moments p) i=16*p i := by
    dsimp only [moments]; simp_rw [sum_mul]; rw [sum_comm]
    calc _ = ∑ j,p j*(∑ k,((sign j k:ℝ)*sign k i)) := by
              apply sum_congr rfl; intro j _; rw [mul_sum]; apply sum_congr rfl; intros; ring
         _ = 16*p i := by
              have h j : ∑ k,((sign j k:ℝ)*sign k i)=if j=i then 16 else 0 := by
                exact_mod_cast gram j i
              simp_rw [h]; simp [mul_ite,Finset.sum_ite_eq',mul_comm]
  let w := fun i ↦ moments m i/16
  have formula i : moments m i=(1:ℝ)+(sign 1 i:ℝ)*a+(sign 2 i:ℝ)*b+
      (sign 4 i:ℝ)*c+(sign 8 i:ℝ)*d+(sign 15 i:ℝ)*e := by
    dsimp [moments,m]; simp [Fin.sum_univ_succ,sign]; ring
  have feas : (∀ i,0≤w i) ↔ a+b+c+d-1≤e ∧ e≤1-(a+b+c+d)+2*a := by
    constructor
    · intro ok; have lo := ok 15; have hi := ok 14; dsimp only [w] at lo hi
      rw [formula] at lo hi; norm_num [sign] at lo hi; constructor <;> linarith
    · rintro ⟨lo,hi⟩ i; dsimp only [w]; rw [formula]; fin_cases i <;> norm_num [sign] <;> linarith
  have recover (p : Fin 16 → ℝ) (h : moments p=m) : p=w := by
    funext i; have z := inv p i; rw [h] at z; dsimp [w]; linarith
  constructor
  · rintro ⟨p,⟨nn,h⟩,_⟩; rw [recover p h] at nn; exact feas.mp nn
  · intro ok; refine ⟨w,⟨feas.mpr ok,?_⟩,fun p h ↦ recover p h.2⟩; funext i
    have eq := inv m i; dsimp only [moments,w] at *
    calc _ = (∑ t,(∑ j,m j*(sign j t:ℝ))*(sign t i:ℝ))/16 := by
              rw [sum_div]; apply sum_congr rfl; intros; ring
         _ = m i := by linarith

end MathlibExt.Probability.FiveCounterFourthMomentExtension
