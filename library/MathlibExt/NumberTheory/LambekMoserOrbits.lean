/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classify integer polynomials with pairwise coprime orbits

## References

* L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 5, “On Relatively Prime Sequences Formed by Iterating Polynomials”, Theorem 2, pp. 47–48.
-/

namespace Polynomial

private abbrev SignUnit (x : ℤ) := x = 1 ∨ x = -1

private theorem orbit_criterion (P : ℤ[X]) :
    (∀ c : ℤ, Pairwise (fun i j : ℕ ↦ IsCoprime (P.eval^[i] c) (P.eval^[j] c))) ↔
      ∀ k : ℕ, SignUnit (P.eval^[k+1] 0) := by
  constructor
  · intro H k
    have h := H 0 (i := 0) (j := k+1) (by omega)
    exact Int.isUnit_iff.mp (isCoprime_zero_left.mp h)
  · intro H c
    have mod (z : ℤ) (k : ℕ) : z ∣ P.eval^[k] z - P.eval^[k] 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ih.trans (sub_dvd_eval_sub (P.eval^[k] z) (P.eval^[k] 0) P)
    have forward {i j : ℕ} (lt : i < j) : IsCoprime (P.eval^[i] c) (P.eval^[j] c) := by
      let k := j-i-1
      rw [show j = (k+1)+i by dsimp [k]; omega, Function.iterate_add_apply]
      obtain ⟨r,hr⟩ := mod (P.eval^[i] c) (k+1)
      rcases H k with hp | hp <;> rw [hp] at hr
      · exact ⟨-r,1,by linear_combination hr⟩
      · exact ⟨r,-1,by linear_combination -hr⟩
    intro i j h; rcases lt_or_gt_of_ne h with hi | hj
    · exact forward hi
    · exact (forward hj).symm

private abbrev Pattern (P : ℤ[X]) :=
  (P.eval 0 = 1 ∧ (P.eval 1 = 1 ∨ (P.eval 1 = -1 ∧ SignUnit (P.eval (-1))))) ∨
  (P.eval 0 = -1 ∧ (P.eval (-1) = -1 ∨ (P.eval (-1) = 1 ∧ SignUnit (P.eval 1))))

private lemma pattern_iff (P : ℤ[X]) : (∀ k : ℕ, SignUnit (P.eval^[k+1] 0)) ↔ Pattern P := by
  constructor
  · intro H
    have h₁ : SignUnit (P.eval 0) := H 0
    have h₂ : SignUnit (P.eval (P.eval 0)) := H 1
    have h₃ : SignUnit (P.eval (P.eval (P.eval 0))) := H 2
    rcases h₁ with hp | hp <;> rw [hp] at h₂ h₃
    · left; refine ⟨hp,?_⟩; rcases h₂ with h | h
      · exact .inl h
      · exact .inr ⟨h,h ▸ h₃⟩
    · right; refine ⟨hp,?_⟩; rcases h₂ with h | h
      · exact .inr ⟨h,h ▸ h₃⟩
      · exact .inl h
  · intro H k
    have stable (s : ℤ) (h₀ : P.eval 0 = s) (hs : P.eval s = s) (k : ℕ) : P.eval^[k+1] 0 = s := by
      induction k with
      | zero => exact h₀
      | succ k ih => rw [Function.iterate_succ_apply', ih, hs]
    have closed (h₀ : SignUnit (P.eval 0)) (hpos : SignUnit (P.eval 1))
        (hneg : SignUnit (P.eval (-1))) (k : ℕ) : SignUnit (P.eval^[k+1] 0) := by
      induction k with
      | zero => exact h₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']; rcases ih with h | h <;> rw [h] <;> assumption
    rcases H with ⟨h₀,h | ⟨h,h'⟩⟩ | ⟨h₀,h | ⟨h,h'⟩⟩
    · exact Or.inl (stable _ h₀ h k)
    · exact closed (.inl h₀) (.inr h) h' k
    · exact Or.inr (stable _ h₀ h k)
    · exact closed (.inr h₀) h' (.inl h) k

private lemma two_roots {R : ℤ[X]} {a : ℤ} (ha : a ≠ 0) (h₀ : R.eval 0 = 0)
    (h₁ : R.eval a = 0) : X*(X-C a) ∣ R := by
  obtain ⟨S,hS⟩ := (X_dvd_iff (f := R)).mpr (by rwa [coeff_zero_eq_eval_zero])
  rw [hS,eval_mul,eval_X] at h₁
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp h₁).resolve_left ha : S.eval a = 0)
  exact ⟨T,by rw [hS,hT,mul_assoc]⟩

private lemma three_roots {P Q : ℤ[X]} (h₀ : P.eval 0 = Q.eval 0)
    (hpos : P.eval 1 = Q.eval 1) (hneg : P.eval (-1) = Q.eval (-1)) :
    ∃ r, P = Q + X*(X^2-1)*r := by
  obtain ⟨s,hs⟩ := two_roots (R := P-Q) (a := 1) one_ne_zero (by simp [h₀]) (by simp [hpos])
  have h := congrArg (eval (-1)) hs
  simp [hneg] at h
  have hr : s.eval (-1) = 0 := by omega
  obtain ⟨r,hr'⟩ := dvd_iff_isRoot.mpr (show s.IsRoot (-1) from hr)
  refine ⟨r,?_⟩; rw [hr'] at hs; simp only [C_1,C_neg] at hs; linear_combination hs

/-- **Lambek–Moser classification of relatively prime orbits.** An integer polynomial has
pairwise coprime iterates from every integer seed, counting the seed itself, if and only if
it belongs to one of the six displayed families.

Source: L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Chapter 5, “On Relatively Prime Sequences Formed by Iterating Polynomials”, Theorem 2, pp. 47–48. -/
public theorem pairwise_coprime_iterates_iff (P : ℤ[X]) :
    (∀ c : ℤ, Pairwise (fun i j : ℕ ↦ IsCoprime (P.eval^[i] c) (P.eval^[j] c))) ↔
    ∃ Q : ℤ[X], P = 1 + X*(X-1)*Q ∨ P = 1-X-X^2 + X*(X^2-1)*Q ∨
      P = 1-2*X^2 + X*(X^2-1)*Q ∨ P = 2*X^2-1 + X*(X^2-1)*Q ∨
      P = X^2-X-1 + X*(X^2-1)*Q ∨ P = -1 + X*(X+1)*Q := by
  rw [orbit_criterion,pattern_iff]
  constructor
  · rintro (⟨h₀,h₁ | ⟨h₁,hneg | hneg⟩⟩ | ⟨h₀,hneg | ⟨hneg,h₁ | h₁⟩⟩)
    · obtain ⟨r,hr⟩ := two_roots (R := P-1) (a := 1) one_ne_zero (by simp [h₀]) (by simp [h₁])
      refine ⟨r,.inl ?_⟩; simp only [C_1] at hr; linear_combination hr
    · obtain ⟨r,hr⟩ := three_roots (P := P) (Q := 1-X-X^2)
          (by norm_num [h₀]) (by norm_num [h₁]) (by norm_num [hneg])
      exact ⟨r,.inr (.inl hr)⟩
    · obtain ⟨r,hr⟩ := three_roots (P := P) (Q := 1-2*X^2)
          (by norm_num [h₀]) (by norm_num [h₁]) (by norm_num [hneg])
      exact ⟨r,.inr (.inr (.inl hr))⟩
    · obtain ⟨r,hr⟩ := two_roots (R := P+1) (a := -1) (by decide) (by simp [h₀]) (by simp [hneg])
      refine ⟨r,.inr (.inr (.inr (.inr (.inr ?_))))⟩; simp only [C_neg,C_1,sub_neg_eq_add] at hr
      linear_combination hr
    · obtain ⟨r,hr⟩ := three_roots (P := P) (Q := 2*X^2-1)
          (by norm_num [h₀]) (by norm_num [h₁]) (by norm_num [hneg])
      exact ⟨r,.inr (.inr (.inr (.inl hr)))⟩
    · obtain ⟨r,hr⟩ := three_roots (P := P) (Q := X^2-X-1)
          (by norm_num [h₀]) (by norm_num [h₁]) (by norm_num [hneg])
      exact ⟨r,.inr (.inr (.inr (.inr (.inl hr))))⟩
  · rintro ⟨Q,h|h|h|h|h|h⟩ <;> subst P <;> norm_num [Pattern, SignUnit]

end Polynomial
