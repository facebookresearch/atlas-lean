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
# Recovering crowded bucket sizes from random key thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan studies dictionary addresses and
collisions. The thinning experiment, factorization and its invisible loads are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CollisionFreeThinningFactorization
open Polynomial

/-- **Single-bucket survival polynomial under independent retention.** With $n$
fixed keys and retention chance $t$, a bucket survives when zero or one key is retained.
For at least two keys the two binomial terms factor into powers of $1-t$ and one additional
linear factor. Buckets with zero or one key always pass the test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses collisions in dictionary
buckets. The independent thinning test is defined here. -/
noncomputable def bucket : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | k+2 => (1-X)^(k+1)*(1+C ((k:ℝ)+1)*X)

/-- **Exactly the crowded loads are visible from whole-directory survival.**
List the integer bucket sizes of a fixed directory and independently retain individual
keys. The product of single-bucket survival polynomials records the whole test. At the
negative reciprocal of $m+1$, its root multiplicity is exactly the number of buckets of
size $m+2$. Two directories give the same polynomial exactly when their crowded sizes
agree with multiplicity. With total key count and bucket count also given, their complete
size inventories agree, including singletons and empty buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan uses hash addresses and collisions.
The negative-root recovery and classification of indistinguishable inventories are proved here.
-/
theorem inventory (L M : List ℕ) :
    let P := fun s : List ℕ ↦ (s.map bucket).prod
    (∀ m : ℕ,rootMultiplicity (-(1:ℝ)/((m:ℝ)+1)) (P L)=L.count (m+2)) ∧
      (P L=P M ↔ (L.filter (2 ≤ ·)).Perm (M.filter (2 ≤ ·))) ∧
      (P L=P M → L.sum=M.sum → L.length=M.length → L.Perm M) := by
  classical
  intro P
  have at0 n : (bucket n).eval 0=1 := by rcases n with _|(_|k) <;> simp [bucket]
  have nz n : bucket n≠0 := fun z ↦ by have e := at0 n; rw [z,eval_zero] at e; norm_num at e
  have pn (L : List ℕ) : P L≠0 := by induction L with
                                      | nil => simp [P]
                                      | cons n s ih => exact mul_ne_zero (nz n) ih
  have single (m n : ℕ) : rootMultiplicity (-(1:ℝ)/(m+1)) (bucket n)=if n=m+2 then 1 else 0 := by
    rcases n with _|(_|k)
    · simp [bucket]
    · simp [bucket]
    · let u : ℝ := (k:ℝ)+1; let v : ℝ := (m:ℝ)+1
      have up : 0 < u := by dsimp [u]; positivity
      have vp : 0 < v := by dsimp [v]; positivity
      have fac : 1+C u*X=C u*(X-C (-1/u)) := by rw [mul_sub,← C_mul]; field_simp; simp [add_comm]
      change rootMultiplicity (-1/v) ((1-X)^(k+1)*(1+C u*X))=_
      rw [rootMultiplicity_mul (nz (k+2)),rootMultiplicity_eq_zero (p := (1-X)^(k+1)) (by
        dsimp [IsRoot]; simp only [eval_pow,eval_sub,eval_one,eval_X]; exact pow_ne_zero _ (by
          rw [neg_div]; have h := div_pos one_pos vp; linarith)),zero_add,
        fac,rootMultiplicity_C_mul up.ne',rootMultiplicity_X_sub_C]
      by_cases e : k=m
      · subst k; simp [u,v]
      · have diff : -1/v≠ -1/u := by
          intro h; field_simp [up.ne',vp.ne'] at h; apply e
          dsimp [u,v] at h; exact_mod_cast (by linarith : (k:ℝ)=(m:ℝ))
        simp [diff,e]
  have mult (s : List ℕ) (m : ℕ) : rootMultiplicity (-(1:ℝ)/(m+1)) (P s)=s.count (m+2) := by
    induction s with
    | nil => simp [P]
    | cons k s ih =>
      change rootMultiplicity _ (bucket k*P s)=_
      rw [rootMultiplicity_mul (mul_ne_zero (nz _) (pn _)),single,ih]
      by_cases e : k=m+2 <;> simp [e,add_comm]
  have trim (s : List ℕ) : P (s.filter (2 ≤ ·))=P s := by
    induction s with
    | nil => rfl
    | cons n s ih => rcases n with _|(_|k) <;> simp [P] at ih <;> simp [P,bucket,ih]
  have iff : P L=P M ↔ (L.filter (2 ≤ ·)).Perm (M.filter (2 ≤ ·)) := by
    constructor
    · intro eq; apply List.perm_iff_count.mpr; intro n
      by_cases large : 2 ≤ n
      · have le : decide (2 ≤ n)=true := decide_eq_true large
        rw [List.count_filter (p := fun x : ℕ ↦ decide (2 ≤ x)) (l := L) le,
          List.count_filter (p := fun x : ℕ ↦ decide (2 ≤ x)) (l := M) le]
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
        rw [Nat.add_comm 2 k,← mult L,eq,mult]
      · have zero (s : List ℕ) : (s.filter (2 ≤ ·)).count n=0 := List.count_eq_zero.mpr (by
          intro h; exact large (of_decide_eq_true (List.mem_filter.mp h).2))
        rw [zero,zero]
    · intro perm; rw [← trim L,← trim M]; exact (perm.map bucket).prod_eq
  have keys (s : List ℕ) : s.sum=(s.filter (2 ≤ ·)).sum+s.count 1 := by
    induction s with
    | nil => simp
    | cons n s ih => rcases n with _|(_|k) <;> simp [ih] <;> omega
  have bins (s : List ℕ) : s.length=(s.filter (2 ≤ ·)).length+s.count 0+s.count 1 := by
    induction s with
    | nil => simp
    | cons n s ih => rcases n with _|(_|k) <;> simp [ih] <;> omega
  refine ⟨mult L,iff,?_⟩; intro eq sk sb; have perm := iff.mp eq
  have so := perm.sum_eq; have le := perm.length_eq
  apply List.perm_iff_count.mpr; intro n; rcases n with _|(_|k)
  · have a := bins L; have b := bins M; have c := keys L; have d := keys M; omega
  · change L.count 1=M.count 1; have c := keys L; have d := keys M; omega
  · rw [← mult L,eq,mult]

end MathlibExt.Combinatorics.CollisionFreeThinningFactorization
