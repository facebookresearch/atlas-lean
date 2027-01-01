/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Moment ambiguity of repeated symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, corrupted words, p. 133. Vadhan considers corruption of finite words. The independent
duplication channel and its moment-based ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DuplicatingRunMomentAliases
open Finset

/-- **Mean expanded run length with independent single-symbol duplication.** Every
symbol survives and independently produces one extra copy with probability $p$.
Thus the sequence of distinct run labels is preserved, while their lengths fluctuate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, corrupted words, p. 133. Vadhan studies corrupted words. This length-changing random
channel is defined here. -/
def mean (p : ℝ) (k : ℕ) := (k:ℝ)*(1+p)

/-- **Exactly two algebraic rate branches can fit the run means and total variance.**
Let the named run lengths in two words be natural numbers, with a positive reference
total and interior probabilities for independent single-symbol duplication. The
per-run means and the total output-length variance agree exactly when all run lengths
scale by the ratio of the two expansion factors and the candidate rate is the reference
rate or its reflected value $(1-p)/(1+p)$. One known positive original run length
forces uniqueness. The two branches genuinely differ for integral examples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, corrupted words, p. 133. Vadhan considers transmission of finite words. The moment
ambiguity for independent duplication and its integer example are proved here. -/
theorem fits {I : Type*} [Fintype I] (L M : I → ℕ) (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Ioo 0 1) (pop : 0 < ∑ i, (L i : ℝ)) :
    let obs := (∀ i,mean p (L i)=mean q (M i)) ∧
      (∑ i,(L i:ℝ))*p*(1-p)=(∑ i,(M i:ℝ))*q*(1-q)
    (obs ↔ (∀ i,(M i:ℝ)=(L i:ℝ)*(1+p)/(1+q)) ∧ (q=p ∨ q=(1-p)/(1+p))) ∧
      (obs → ∀ i,0<L i → L i=M i → p=q ∧ L=M) ∧
      (mean (1/3) 9=mean (1/2) 8 ∧ (9:ℝ)*(1/3)*(1-1/3)=8*(1/2)*(1-1/2)) := by
  intro obs; have pn : 1+p≠0 := by linarith [hp.1]
  have qn : 1+q≠0 := by linarith [hq.1]
  have eqv : obs ↔ (∀ i,(M i:ℝ)=(L i:ℝ)*(1+p)/(1+q)) ∧ (q=p ∨ q=(1-p)/(1+p)) := by
    constructor
    · rintro ⟨m,v⟩; refine ⟨fun i ↦ (eq_div_iff qn).mpr (m i).symm,?_⟩
      have u := sum_congr (s₁ := univ) rfl (fun i _ ↦ m i)
      simp only [mean,← sum_mul] at u
      have fact : (q-p)*(q*(1+p)-(1-p))=0 := by
        apply mul_left_cancel₀ pop.ne'; linear_combination (1+q)*v-q*(1-q)*u
      rcases mul_eq_zero.mp fact with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr ((eq_div_iff pn).mpr (sub_eq_zero.mp h))
    · rintro ⟨len,branch⟩; have m i : mean p (L i)=mean q (M i) := ((eq_div_iff qn).mp (len i)).symm
      have u := sum_congr (s₁ := univ) rfl (fun i _ ↦ m i); simp only [mean,← sum_mul] at u
      refine ⟨m,?_⟩; apply mul_right_cancel₀ qn
      rcases branch with h|h
      · subst q; linear_combination p*(1-p)*u
      · have h' := (eq_div_iff pn).mp h
        linear_combination q*(1-q)*u+(∑ i,(L i:ℝ))*(q-p)*h'
  refine ⟨eqv,?_,by norm_num [mean]⟩; intro O i positive fixed
  have x := O.1 i; rw [← fixed] at x; have pq : p=q := by
    have eq := mul_left_cancel₀ (by exact_mod_cast positive.ne' : (L i:ℝ)≠0) x
    linarith only [eq]
  refine ⟨pq,?_⟩; funext j; have h := O.1 j; rw [pq] at h
  exact_mod_cast mul_right_cancel₀ qn h

end MathlibExt.InformationTheory.DuplicatingRunMomentAliases
