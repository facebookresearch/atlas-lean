/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import MathlibExt.Algebra.Order.BigOperators.LargestTerms

/-!
# Optimal fixed-seed mass rounding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41; §6.1.1, Definition 6.2 and Lemma 6.3(7), p. 169. Vadhan asks about
changing the random choice model and identifies statistical distance with half the one-norm.
Optimal allocation for a fixed seed count is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteSeedMassRounding
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Shortfall in seed counts.** For real target counts and a nonnegative integer allocation,
add all positive shortfalls: the value is $\sum_i \max(x_i - c_i, 0)$. When the targets are
nonnegative and both vectors have the same total $B>0$, dividing by $B$ gives the statistical
distance between the laws $x/B$ and $c/B$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41; §6.1.1, Definition 6.2 and Lemma 6.3(7), p. 169. Lemma 6.3 gives the
half-norm interpretation. This rescaling is in units of individual seeds. -/
noncomputable def shortfall (x : I → ℝ) (c : I → ℕ) := ∑ i, max (x i-c i) 0

/-- **Largest remainders minimize statistical distance.** On a finite alphabet let the
targets $x_i$ be nonnegative reals summing to a natural number $B$ (possibly $0$), with floors
$f_i = \lfloor x_i \rfloor$ and remainders $r_i = x_i - f_i$. There is a set $S$ of outcomes
with $r_j \le r_i$ whenever $i \in S$ and $j \notin S$ (ties are allowed in this condition)
such that the count table $c_i = f_i + [i \in S]$ has total $B$, has shortfall exactly
$\sum_{i \notin S} r_i$, and has shortfall at most that of every natural-number count table of
total $B$. When $B > 0$, dividing the shortfall by $B$ gives the statistical distance (see
`shortfall`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41; §6.1.1, Definition 6.2 and Lemma 6.3(7), p. 169. Problem 2.2 asks about
changing the random-source model. This exact finite-budget approximation theorem is derived here.
-/
theorem optimal (B : ℕ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hB : ∑ i, x i = B) :
    let f := fun i ↦ ⌊x i⌋₊; let r := fun i ↦ x i - f i
    ∃ S : Finset I, (∀ i ∈ S, ∀ j ∉ S, r j ≤ r i) ∧
      let c := fun i ↦ f i + if i ∈ S then 1 else 0
      (∑ i, c i) = B ∧ shortfall x c = ∑ i ∈ Sᶜ, r i ∧
        ∀ d : I → ℕ, (∑ i, d i) = B → shortfall x c ≤ shortfall x d := by
  intro f r
  have hi i : (f i : ℝ) ≤ x i := Nat.floor_le (hx i)
  have upper i : x i < f i+1 := Nat.lt_floor_add_one _
  have low : (∑ i, f i) ≤ B := by
    have e : (∑ i, (f i:ℝ)) ≤ B := (sum_le_sum fun i _ ↦ hi i).trans_eq hB
    exact_mod_cast e
  let k := B - ∑ i, f i
  have hk : k ≤ Fintype.card I := by
    have e : ∑ i, x i ≤ ∑ i, ((f i:ℝ)+1) := sum_le_sum fun i _ ↦ (upper i).le
    rw [hB,sum_add_distrib] at e; simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at e
    have b : B ≤ (∑ i, f i) + Fintype.card I := by exact_mod_cast e
    dsimp [k]; omega
  obtain ⟨S, sz, sep⟩ := Finset.exists_card_eq_forall_le r hk
  refine ⟨S,sep,?_⟩; intro c
  have sumc : ∑ i, c i = B := by dsimp [c]; rw [sum_add_distrib,sum_boole]; simp [sz,k,low]
  have frac i : 0 ≤ r i ∧ r i ≤ 1 := ⟨sub_nonneg.mpr (hi i),by dsimp [r]; linarith [upper i]⟩
  obtain ⟨t,t0,t1,above,below⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (∀ i ∈ S, t ≤ r i) ∧ ∀ i ∉ S, r i ≤ t := by
    by_cases h : S.Nonempty
    · obtain ⟨i,mem,least⟩ := S.exists_min_image r h
      exact ⟨r i,(frac i).1,(frac i).2,least,sep i mem⟩
    · exact ⟨1,zero_le_one,le_rfl,by simp [not_nonempty_iff_eq_empty.mp h],fun i _ ↦ (frac i).2⟩
  have atc i : max (x i-c i) 0 = if i ∈ S then 0 else r i := by
    by_cases e : i ∈ S <;>
      simp [c,e,r,hi,max_eq_right (by linarith [upper i] : x i - (f i + 1) ≤ 0)]
  refine ⟨sumc,?_,?_⟩
  · unfold shortfall; simp_rw [atc]; rw [sum_ite]
    simp only [subset_univ, filter_mem_eq_of_subset, sum_const_zero, zero_add]
    congr 1; ext i; simp
  · intro d hd
    have dual i : max (x i-c i) 0 + t*c i ≤ max (x i-d i) 0 + t*d i := by
      have H := hi i; have U := upper i; rw [atc]; unfold c
      by_cases sm : d i ≤ f i
      · have D : (d i : ℝ) ≤ f i := by exact_mod_cast sm
        rw [max_eq_left (by linarith)]; by_cases m : i ∈ S
        · simp [m]; have e := above i m; dsimp [r] at e
          nlinarith [mul_nonneg (sub_nonneg.mpr D) (sub_nonneg.mpr t1)]
        · simp [m,r]; nlinarith [mul_nonneg (sub_nonneg.mpr D) (sub_nonneg.mpr t1)]
      · have D : (f i : ℝ)+1 ≤ d i := by exact_mod_cast Nat.lt_of_not_ge sm
        rw [max_eq_right (by linarith)]; by_cases m : i ∈ S
        · simp [m]; nlinarith [mul_nonneg t0 (sub_nonneg.mpr D)]
        · simp [m,r]; have e := below i m; dsimp [r] at e
          nlinarith [mul_nonneg t0 (sub_nonneg.mpr D)]
    have e := sum_le_sum (s := univ) fun i _ ↦ dual i
    simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sumc,hd,add_le_add_iff_right] at e; exact e

end MathlibExt.Probability.FiniteSeedMassRounding
