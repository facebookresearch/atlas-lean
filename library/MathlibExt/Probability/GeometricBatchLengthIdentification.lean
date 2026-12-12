/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Geometric batches of unknown finite-support increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, expected running time and repeated trials, pp. 19–23; §2.3.1, independent samples,
p. 24. Vadhan discusses repetition, randomized running times and independent sampling. The
compound count observation and simultaneous identification are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.GeometricBatchLengthIdentification
open Polynomial Finset

/-- **Transform of a positive geometric batch.** Sum independent identically distributed increments
with polynomial generating function $P$. After each increment stop using fresh independent
Bernoulli($a$) trials, independent of all increments, $0<a\le1$. Summing the geometric series gives
this rational readout at positive arguments at most one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, expected running time and repeated trials, pp. 19–23; §2.3.1, independent samples,
p. 24. Vadhan considers independent repetitions. The geometric number of bounded increments and
its readout are used here. -/
noncomputable def batch (a : ℝ) (P : ℝ[X]) (x : ℝ) := a*P.eval x/(1-(1-a)*P.eval x)

/-- **Finite readings recover the increment law and, unless all increments vanish,
the stopping probability.** Compare bounded count laws
with nonnegative coefficients and value one at one, at positive stopping probabilities at most
one. More distinct readings in the unit interval than the sum of the two degree bounds suffice:
if the transforms agree then the increment laws coincide, and so do the rates unless both laws
are concentrated at zero. Conversely all positive rates give the identical transform in that
exceptional case. Zero increments need not be excluded from a nonconstant law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, expected running time and repeated trials, pp. 19–23; §2.3.1, independent samples,
p. 24. Vadhan discusses independent repetitions and sampling. This rational transform
identification, including the nonidentifiable case, is proved here. -/
theorem recover {I : Type*} [Fintype I] (P Q : ℝ[X]) (p q : ℝ)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (pn : ∀ k, 0 ≤ P.coeff k) (qn : ∀ k, 0 ≤ Q.coeff k) (p1 : P.eval 1 = 1) (q1 : Q.eval 1 = 1)
    (x : I → ℝ) (hx : Function.Injective x) (box : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (many : P.natDegree + Q.natDegree < Fintype.card I) :
    (∀ i,batch p P (x i)=batch q Q (x i)) ↔ P=Q ∧ (p=q ∨ P=1) := by
  have denom (R : ℝ[X]) (nn : ∀ k,0≤R.coeff k) (one : R.eval 1=1) (a : ℝ)
      (ha : a ∈ Set.Ioc (0:ℝ) 1) i : 0<1-(1-a)*R.eval (x i) := by
    have le : R.eval (x i)≤R.eval 1 := by
      rw [eval_eq_sum_range,eval_eq_sum_range]
      apply sum_le_sum; intro k _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (box i).1 (box i).2 _) (nn k)
    rw [one] at le; nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr le),ha.1]
  constructor
  · intro same; let L := C p*P-C q*Q; let R := C (p-q)*(P*Q)
    have eq : L=R := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ hx
      · intro i
        have e := (div_eq_div_iff (denom P pn p1 p hp i).ne' (denom Q qn q1 q hq i).ne').mp (same i)
        simp only [L,R,eval_sub,eval_mul,eval_C]; linarith only [e]
      · have b := natDegree_sub_le (C p*P) (C q*Q)
        dsimp [L,R]; rw [natDegree_C_mul hp.1.ne',natDegree_C_mul hq.1.ne'] at b
        have c := natDegree_mul_le (p := C (p-q)) (q := P*Q); rw [natDegree_C] at c
        have f := natDegree_mul_le (p := P) (q := Q); omega
    have P0 : P≠0 := by rintro rfl; simp at p1
    have Q0 : Q≠0 := by rintro rfl; simp at q1
    have sameRate (e : p=q) : P=Q := by
      have z : C p*P=C p*Q := by dsimp [L,R] at eq; simpa [← e,sub_eq_zero] using eq
      exact mul_left_cancel₀ (C_ne_zero.mpr hp.1.ne') z
    by_cases e : p=q; · exact ⟨sameRate e,Or.inl e⟩
    have b := natDegree_sub_le (C p*P) (C q*Q); change L.natDegree≤_ at b
    rw [eq,natDegree_C_mul hp.1.ne',natDegree_C_mul hq.1.ne'] at b
    change (C (p-q)*(P*Q)).natDegree≤_ at b
    rw [natDegree_C_mul (sub_ne_zero.mpr e),natDegree_mul P0 Q0] at b
    have deg : P.natDegree=0 ∨ Q.natDegree=0 := by omega
    have const {S : ℝ[X]} (h : S.natDegree=0) (u : S.eval 1=1) : S=1 := by
      have v := eq_C_of_natDegree_eq_zero h; rw [v,eval_C] at u; simpa [u] using v
    rcases deg with d|d
    · have one := const d p1; subst P; dsimp [L,R] at eq; simp only [mul_one,one_mul,C_sub] at eq
      have prod : C p*Q=C p*1 := by linear_combination -eq
      exact ⟨(mul_left_cancel₀ (C_ne_zero.mpr hp.1.ne') prod).symm,Or.inr rfl⟩
    · have one := const d q1; subst Q; dsimp [L,R] at eq; simp only [mul_one,C_sub] at eq
      have prod : C q*P=C q*1 := by linear_combination eq
      have e1 := mul_left_cancel₀ (C_ne_zero.mpr hq.1.ne') prod; exact ⟨e1,Or.inr e1⟩
  · rintro ⟨rfl,e|e⟩ i
    · rw [e]
    · subst P; simp [batch,hp.1.ne',hq.1.ne']

end MathlibExt.Probability.GeometricBatchLengthIdentification
