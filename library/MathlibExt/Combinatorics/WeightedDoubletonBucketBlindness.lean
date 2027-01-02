/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# A blind load direction in weighted bucket readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan describes storing keys by bucket. The weighted occupancy
experiment and its invisible inventory changes are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.WeightedDoubletonBucketBlindness
open Polynomial

/-- **Weighted singleton and doubleton signal in the negated retention coordinate.**
In the input polynomial the coefficient of degree $k$ is the inventory of load-$k$
buckets. For $-1\le z\le0$, within each bucket retain each key independently with probability
$-z$, so the rejection probability is $1+z$. With
$H(z)=p(1+z)$, the first term $z^2 H''(z)/3$ gives two thirds of the expected number of
doubletons. The second term $-z H'(z)$ gives the expected number of singletons. The formula
extends to signed inventories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan studies collisions of keys assigned to buckets. The mixed
occupancy response is defined here. -/
noncomputable def response (p : ℚ[X]) : ℚ[X] :=
  let H := taylor 1 p
  C (1/3)*X^2*H.derivative.derivative-X*H.derivative

private theorem diagonal (p : ℚ[X]) (k : ℕ) : (response p).coeff k =
    (k:ℚ)*(k-4)/3*(taylor 1 p).coeff k := by
  dsimp only [response]; rw [mul_assoc,coeff_sub,coeff_C_mul]
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul]; cases k with
    | zero => simp [coeff_X_pow_mul',coeff_derivative]; ring
    | succ k =>
      rw [show k+1+1=k+2 by omega,coeff_X_pow_mul]; simp only [coeff_derivative]; push_cast; ring

/-- **Only the constant and centered quartic inventory directions are invisible.**
For rational inventory polynomials of degree at most $D$, agreement at more than $D$
different settings occurs precisely when their difference is a constant plus a multiple
of $(X-1)^4$. Even among nonnegative integer inventories, equal bucket and key totals
do not remove the quartic ambiguity: the positive and negative parts of that centered
fourth power are distinct directories with identical signals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan describes a static hash table. The blind subspace and the
concrete indistinguishable inventories are proved here. -/
theorem blind (p q : ℚ[X]) (D : ℕ) (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ D)
    (S : Finset ℚ) (many : D < S.card) :
    ((∀ z∈S,(response p).eval z=(response q).eval z) ↔
      ∃ a b : ℚ, p-q=C a+C b*(X-1)^4) ∧
      (let A : ℚ[X] := X^4+6*X^2+1; let B : ℚ[X] := 4*X^3+4*X
       A≠B ∧ A.eval 1=B.eval 1 ∧ A.derivative.eval 1=B.derivative.eval 1 ∧
         response A=response B) := by
  have bd (P : ℚ[X]) : (response P).natDegree ≤ P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk; rw [diagonal]
    rw [coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using hk),mul_zero]
  have ker (P Q : ℚ[X]) : response P=response Q ↔ ∃ a b : ℚ,P-Q=C a+C b*(X-1)^4 := by
    let H := taylor 1 (P-Q)
    have tr k : H.coeff k=(taylor 1 P).coeff k-(taylor 1 Q).coeff k := by simp [H]
    have eqv : response P=response Q ↔ ∀ k, k≠0 → k≠4 → H.coeff k=0 := by
      constructor
      · intro e k nz ne; have h := congrArg (fun A : ℚ[X] ↦ A.coeff k) e
        rw [diagonal,diagonal] at h; rw [tr,sub_eq_zero]
        apply mul_left_cancel₀ _ h; exact div_ne_zero (mul_ne_zero (by exact_mod_cast nz)
          (sub_ne_zero.mpr (by exact_mod_cast ne))) (by norm_num)
      · intro h; ext k; rw [diagonal,diagonal]; by_cases z : k=0
        · simp [z]
        by_cases f : k=4
        · norm_num [f]
        have e := h k z f; rw [tr,sub_eq_zero] at e; rw [e]
    rw [eqv]; constructor
    · intro only; have repr : H=C (H.coeff 0)+C (H.coeff 4)*X^4 := by
        ext k; by_cases z : k=0
        · simp [z,coeff_X_pow]
        by_cases f : k=4
        · simp [f,coeff_C_mul,coeff_X_pow]
        rw [only k z f,coeff_add,coeff_C_mul,coeff_X_pow]; simp [coeff_C,z,f]
      refine ⟨H.coeff 0,H.coeff 4,?_⟩
      have back := congrArg (taylor (-1 : ℚ)) repr
      calc
        P-Q=taylor (-1) H := by simp [H,taylor_taylor]
        _=taylor (-1) (C (H.coeff 0)+C (H.coeff 4)*X^4) := back
        _=_ := by simp only [taylor_apply,add_comp,mul_comp,pow_comp,C_comp,X_comp,
          map_neg,C_1,sub_eq_add_neg]
    · rintro ⟨a,b,h⟩ k nz ne; simp only [H,h,taylor_apply,add_comp,mul_comp,pow_comp,C_comp,
        sub_comp,X_comp,one_comp,C_1,add_sub_cancel_right,coeff_add,coeff_C_mul,coeff_X_pow]
      simp [coeff_C,nz,ne]
  constructor
  · rw [← ker]; constructor
    · intro fit; apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun z : S ↦ (z:ℚ))
        Subtype.val_injective (fun z ↦ fit _ z.property)
      simpa using (max_le ((bd p).trans dp) ((bd q).trans dq)).trans_lt many
    · rintro e z _; rw [e]
  · dsimp only
    refine ⟨?_,by norm_num,by norm_num [derivative_pow],(ker ..).mpr ⟨0,1,by simp; ring⟩⟩
    intro e; have h := congrArg (Polynomial.eval 0) e; norm_num at h

end MathlibExt.Combinatorics.WeightedDoubletonBucketBlindness
