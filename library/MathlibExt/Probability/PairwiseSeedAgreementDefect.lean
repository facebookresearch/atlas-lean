/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Equality and slack in the seed-size bound

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(3), p. 75. Vadhan asks for a lower bound on the
number of equally likely seeds. The per-seed second-moment identity, unequal weights and equality
conditions are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairwiseSeedAgreementDefect
open Finset
variable {R X Y : Type*} [Fintype R] [Fintype X] [Fintype Y] [DecidableEq R] [DecidableEq Y]

/-- **Centered agreement score.** For two seeds, compare their outputs on every key and
add $q-1$ for each agreement and $-1$ for every disagreement, then add one, where $q$ is the
finite alphabet size. This retains multiplicity when two seeds specify the same function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(3), p. 75. Vadhan's seed-count exercise
suggests orthogonal contrasts. This score is the resulting row comparison, derived here. -/
noncomputable def score (H : R → X → Y) (s t : R) : ℝ :=
  1 + ∑ x, ((if H t x = H s x then (Fintype.card Y : ℝ) else 0)-1)

/-- **Per-seed defect in the independence bound.** Suppose a finite nonnegative unit-mass
seed table makes each key uniform over $q>0$ outputs and each distinct pair independently
uniform. For $K=1+n(q-1)$, where $n$ is the number of keys, the sum over seeds other than
$s$ of the squared agreement score weighted by their probabilities is $K(1-Kp_s)$. Thus
every atom is at most $1/K$, and it attains this bound precisely when every other seed of
positive mass has score zero. No equal seed weights or distinct seed tables are assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(3), p. 75. Problem 3.5(3) asks for a
cardinality lower bound for a uniform seed. The weighted defect identity and rowwise equality
cases are local. -/
theorem defect (H : R → X → Y) (p : R → ℝ) (hp : ∀ t, 0 ≤ p t) (ht : ∑ t, p t = 1)
    (hY : 0 < Fintype.card Y)
    (one : ∀ x y, (∑ t, if H t x = y then p t else 0) = (Fintype.card Y : ℝ)⁻¹)
    (two : ∀ x z, x ≠ z → ∀ y v, (∑ t, if H t x = y ∧ H t z = v then p t else 0) =
      ((Fintype.card Y : ℝ) ^ 2)⁻¹) (s : R) :
    let K : ℝ := 1 + Fintype.card X*((Fintype.card Y:ℝ)-1)
    (∑ t ∈ univ.erase s, p t*(score H s t)^2) = K*(1-K*p s) ∧ p s ≤ K⁻¹ ∧
      (p s = K⁻¹ ↔ ∀ t, t ≠ s → 0 < p t → score H s t = 0) := by
  classical
  intro K; let q : ℝ := Fintype.card Y
  have q1 : 1 ≤ q := by dsimp [q]; exact_mod_cast hY
  have q0 : q ≠ 0 := by linarith
  have pos : 0 < K := by dsimp [K]; positivity
  let b := fun x t ↦ if H t x=H s x then (1:ℝ) else 0
  let c := fun x t ↦ q*b x t-1
  have m x : ∑ t, p t*b x t = q⁻¹ := by simpa [b,mul_ite] using one x (H s x)
  have pair x z (h : x ≠ z) : ∑ t, p t*(b x t*b z t) = (q^2)⁻¹ := by
    rw [← two x z h (H s x) (H s z)]; apply sum_congr rfl; intro t _
    dsimp [b]; split_ifs <;> simp_all
  have mean x : ∑ t, p t*c x t = 0 := by
    dsimp [c]; simp_rw [mul_sub,mul_one,show ∀ t, p t*(q*b x t) = q*(p t*b x t) by intro; ring]
    rw [sum_sub_distrib,← mul_sum,m,ht]; field_simp; ring
  have second x z : ∑ t, p t*c x t*c z t = if x=z then q-1 else 0 := by
    have ex t : p t*c x t*c z t = q^2*(p t*(b x t*b z t))-q*(p t*b x t)-q*(p t*b z t)+p t := by
      dsimp [c]; ring
    simp_rw [ex]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,m,m,ht]
    by_cases e : x=z
    · subst z; have idem t : b x t*b x t = b x t := by dsimp [b]; split_ifs <;> norm_num
      simp_rw [idem,m]; simp; field_simp; ring
    · rw [pair x z e,ite_eq_right e]; field_simp; ring
  have scr t : score H s t = 1+∑ x,c x t := by
    unfold score; congr 1; apply sum_congr rfl; intro x _; dsimp [c,b,q]; split_ifs <;> ring
  have tall : (∑ t, p t*(score H s t)^2) = K := by
    have ex t : p t*(score H s t)^2 = p t + 2*(∑ x, p t*c x t) + ∑ x, ∑ z, p t*c x t*c z t := by
      rw [scr,pow_two]; simp_rw [← mul_sum,← sum_mul,← mul_sum]; ring
    simp_rw [ex]
    rw [sum_add_distrib,sum_add_distrib,ht,← mul_sum,sum_comm]
    simp_rw [mean,sum_const_zero,mul_zero,add_zero]; rw [sum_comm]
    have row x : (∑ t, ∑ z, p t*c x t*c z t) = q-1 := by rw [sum_comm]; simp_rw [second]; simp
    simp_rw [row]; simp [K,q]; ring
  have diag : score H s s = K := by simp [score,K]; ring
  have identity := sum_erase_add univ (fun t ↦ p t*(score H s t)^2) (mem_univ s)
  rw [diag,tall] at identity
  have eq : (∑ t ∈ univ.erase s, p t*(score H s t)^2) = K*(1-K*p s) := by linarith
  have nn t : 0 ≤ p t*(score H s t)^2 := mul_nonneg (hp t) (sq_nonneg _)
  have m0 := sum_nonneg (s := univ.erase s) fun t _ ↦ nn t
  rw [eq] at m0; have cap := nonneg_of_mul_nonneg_right m0 pos
  refine ⟨eq,?_,?_⟩
  · rw [← one_div,le_div_iff₀ pos]; linarith
  · constructor
    · intro e t ne pt; rw [e,mul_inv_cancel₀ pos.ne',sub_self,mul_zero] at eq
      have z := (sum_eq_zero_iff_of_nonneg (fun t _ ↦ nn t)).mp eq t
        (mem_erase_of_ne_of_mem ne (mem_univ t))
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left pt.ne')
    · intro h; have z : ∑ t ∈ univ.erase s, p t*(score H s t)^2 = 0 := by
        apply sum_eq_zero; intro t ht; by_cases p0 : p t=0
        · simp [p0]
        · rw [h t (ne_of_mem_erase ht) ((hp t).lt_of_ne (Ne.symm p0))]; ring
      rw [z] at eq; rw [← one_div,eq_div_iff pos.ne']
      nlinarith [(mul_eq_zero.mp eq.symm).resolve_left pos.ne']

end MathlibExt.Probability.PairwiseSeedAgreementDefect
