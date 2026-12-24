/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Minimax conditional abort cost for exact odds doubling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies independently repeated trials. The layer-wise minimax
cost for exact odds conversion is local.
-/

@[expose] public section

namespace MathlibExt.Probability.DoubledOddsLayerAbort
open Polynomial Finset

private def nn (P : ℚ[X]) := ∀ i,0≤P.coeff i
private theorem plus {P Q : ℚ[X]} (a : nn P) (b : nn Q) : nn (P+Q) := fun i ↦ by
  rw [coeff_add]; exact add_nonneg (a i) (b i)
private theorem times {P Q : ℚ[X]} (a : nn P) (b : nn Q) : nn (P*Q) := fun i ↦ by
  rw [coeff_mul]; exact sum_nonneg (fun j _ ↦ mul_nonneg (a _) (b _))
private theorem con (a : ℚ) (ha : 0 ≤ a) : nn (C a) := fun i ↦ by
  rw [coeff_C]; split_ifs <;> linarith
private theorem oneNN : nn 1 := fun i ↦ by rw [coeff_one]; split_ifs <;> norm_num
private theorem varNN : nn X := fun i ↦ by rw [coeff_X]; split_ifs <;> norm_num

private theorem parts (n : ℕ) (U V : ℚ[X]) (u : nn U) (v : nn V) : ∃ E O : ℚ[X],
    nn E ∧ nn O ∧ (U+V)^n=E+V*O ∧ (U-V)^n=E-V*O := by
  induction n with
  | zero => exact ⟨1,0,oneNN,fun _ ↦ by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨E,O,ne,no,pos,neg⟩ := ih
    refine ⟨U*E+V*(V*O),E+U*O,plus (times u ne) (times v (times v no)),plus ne (times u no),?_,?_⟩
    · rw [pow_succ,pos]; ring
    · rw [pow_succ,neg]; ring

/-- **A layer-wise abort budget for exact doubling of an unknown coin's odds.**
`fits n u` holds when there are rational polynomials $Q,R$ with nonnegative coefficients such
that $(1+2X)Q+R=(1+X)^n$ and every coefficient of $R$ is at most $u$ times the corresponding
coefficient of $(1+X)^n$.

Read probabilistically, with at most $n$ independent flips and $X$ the odds coordinate $z$,
the total unnormalized mass polynomial is $(1+z)^n$: $Q$ is the zero-output mass, $2zQ$ the
one-output mass and $R$ the abort mass, whose coefficient in every heads-count layer is
bounded by $u$ times that layer's binomial capacity, with fractional tickets within a layer
allowed. The definition states the polynomial condition, not this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The exact odds-transfer
experiment with a conditional abort cap is defined here. -/
def fits (n : ℕ) (u : ℚ) : Prop := ∃ Q R : ℚ[X], (∀ i,0≤Q.coeff i) ∧
  (∀ i,0≤R.coeff i ∧ R.coeff i≤u*((1+X : ℚ[X])^n).coeff i) ∧
  (1+C 2*X)*Q+R=(1+X)^n

private theorem altBound (u : ℚ) (P R : ℚ[X])
    (h : ∀ i, 0 ≤ R.coeff i ∧ R.coeff i ≤ u * P.coeff i) :
    2*R.eval (-(1/2)) ≤ u*(P.eval (1/2)+P.eval (-(1/2))) := by
  let b : ℚ := 1/2; let m := max R.natDegree P.natDegree+1
  have hr : R.natDegree<m := by dsimp [m]; omega
  have hp : P.natDegree<m := by dsimp [m]; omega
  rw [eval_eq_sum_range' hr,eval_eq_sum_range' hp,eval_eq_sum_range'
      hp,←sum_add_distrib,mul_sum,mul_sum]
  apply sum_le_sum; intro i _; change 2*(R.coeff i*(-b)^i) ≤ u*(P.coeff i*b^i+P.coeff i*(-b)^i)
  have pos : 0≤b^i := by dsimp [b]; positivity
  rcases Nat.even_or_odd i with e|e
  · rw [e.neg_pow]; nlinarith only [mul_le_mul_of_nonneg_right (h i).2 pos]
  · rw [e.neg_pow]; nlinarith only [mul_nonneg (h i).1 pos]

/-- **The optimal worst count-layer abort probability for doubling odds is $2/(3^n+1)$.**
For every $n$, `fits n u` holds if and only if $u\ge2/(3^n+1)$.

Read probabilistically, for a cap of $n$ tosses, a randomized layer allocation simulates
exactly twice the input odds with abort rate at most $u$ in every heads-count layer if and
only if $u\ge2/(3^n+1)$. The guarantee is conditional on the observed count, not averaged
over a chosen input bias: the output weights work for all input biases at once, and the same
allocation reaches the threshold without knowing which layer is tested. The theorem proves
the polynomial statement above, not this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent tosses to reduce error. The exact minimax
abort cost under an odds transfer is established here. -/
theorem minimax (n : ℕ) (u : ℚ) : fits n u ↔ 2 / ((3 : ℚ) ^ n + 1) ≤ u := by
  let k := (3:ℚ)^n+1; have pk : 0<k := by dsimp [k]; positivity
  let P : ℚ[X] := (1+X)^n
  constructor
  · rintro ⟨Q,R,_,hr,model⟩; have z := congrArg (eval (-(1/2):ℚ)) model
    simp only [eval_add,eval_mul,eval_one,eval_C,eval_X,eval_pow] at z; norm_num at z
    have b := altBound u P R hr
    have a : P.eval (1/2)=(3/2:ℚ)^n := by simp [P]; norm_num
    have c : P.eval (-(1/2))=(1/2:ℚ)^n := by
      rw [show P.eval (-(1/2))=(1+ -(1/2:ℚ))^n by simp only [P,eval_pow,eval_add,eval_one,eval_X]]
      norm_num
    rw [a,c,z] at b; apply (div_le_iff₀ pk).2
    have pp : 0<(1/2:ℚ)^n := by positivity
    apply (le_of_mul_le_mul_right _ pp); dsimp only [k]
    rw [show (3/2:ℚ)^n=3^n*(1/2:ℚ)^n by rw [←mul_pow]; norm_num] at b
    linarith only [b]
  · intro upper
    have eqk : (C k : ℚ[X])=(C 3)^n+1 := by simp [k]
    let U : ℚ[X] := C 2+X; let V : ℚ[X] := 1+C 2*X
    have posU : nn U := plus (con 2 (by norm_num)) varNN
    have posV : nn V := plus oneNN (times (con 2 (by norm_num)) varNN)
    obtain ⟨E,O,_,no,hp,hm⟩ := parts n U V posU posV
    obtain ⟨A,B,na,nb,sum,diff⟩ := parts n 1 X oneNN varNN
    have plus' : U+V=C 3*(1+X) := by dsimp [U,V]; simp only [C_ofNat]; ring
    have minus' : U-V=1-X := by dsimp [U,V]; simp only [C_ofNat]; ring
    rw [plus',mul_pow] at hp; rw [minus',diff] at hm
    let Q := C (2/k)*O; let R := C (2/k)*A
    have inv : (C k : ℚ[X])*C (2/k)=2 := by rw [←C_mul,show k*(2/k)=2 by field_simp,C_ofNat]
    have scale : 0≤2/k := by positivity
    refine ⟨Q,R,times (con _ scale) no,fun i ↦ ⟨(times (con _ scale) na) i,?_⟩,?_⟩
    · have c := congrArg (fun t : ℚ[X] ↦ t.coeff i) sum; simp only [coeff_add] at c
      have non := (times varNN nb) i
      dsimp only [R]
      rw [coeff_C_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith only [c,non]) scale).trans
        (mul_le_mul_of_nonneg_right upper (by rw [coeff_one_add_X_pow]; positivity))
    · change V*Q+R=P; apply mul_left_cancel₀ (show (C k : ℚ[X])≠0 by simp [pk.ne'])
      dsimp only [Q,R]
      rw [show C k*(V*(C (2/k)*O)+(C (2/k)*A))=V*(C k*C (2/k))*O+(C k*C (2/k))*A by ring,inv,eqk]
      dsimp only [P]; linear_combination -hp+hm-sum

end MathlibExt.Probability.DoubledOddsLayerAbort
