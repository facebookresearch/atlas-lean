/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeFKN
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma distZero {n} {f g : BoolCube n → ℝ} (h : boolDist f g ≤ 0) : f = g := by
  classical
  have nn (x : BoolCube n) : 0 ≤ (if f x ≠ g x then (1 : ℝ) else 0) := by split <;> norm_num
  have e := Finset.expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ => nn x)
  have z := e.mp (le_antisymm h (expect_nonneg (fun x _ => nn x)))
  funext x; by_contra ne; simpa [ne] using z x (mem_univ x)

/-- **Maximizers of noise stability among balanced Boolean functions.** With input correlation
$0<\rho<1$, a mean-zero sign function has noise stability at most $\rho$. It reaches that
value exactly when its output is one input coordinate or the negation of one coordinate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §2.4, Proposition 2.50, p. 56. -/
theorem unbiased_stability_equality {n : ℕ} {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1)
    (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (bal : (𝔼 x, f x) = 0) :
    boolNoiseStab ρ f ≤ ρ ∧ (boolNoiseStab ρ f = ρ ↔
      ∃ i : Fin n, f = (fun x => cubeVal (x i)) ∨ f = fun x => -cubeVal (x i)) := by
  let a := boolFourierCoeff n f
  have const : a ∅ = 0 := (expect_eq_boolFourierCoeff_empty f).symm.trans bal
  have total : ∑ S, a S ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have norm x : f x ^ 2 = 1 := by rcases hf x with h|h <;> simp [h]
    simp [norm]
  have small (S : Finset (Fin n)) (hne : S.Nonempty) : ρ^S.card ≤ ρ := by
    simpa using pow_le_pow_of_le_one pos.le lt.le (show 1 ≤ S.card from card_pos.mpr hne)
  have pt S : 0 ≤ (ρ-ρ^(S.card)) * a S ^ 2 := by
    rcases S.eq_empty_or_nonempty with e|e
    · simp [e,const]
    · exact mul_nonneg (sub_nonneg.mpr (small S e)) (sq_nonneg _)
  have gap : (∑ S, (ρ-ρ^S.card) * a S ^ 2) = ρ - boolNoiseStab ρ f := by
    simp only [sub_mul,sum_sub_distrib, ← mul_sum,total,mul_one,boolNoiseStab_eq_sum,a]
  have nonneg := sum_nonneg (s := univ) fun S _ => pt S
  refine ⟨by linarith, ⟨?_,?_⟩⟩
  · intro eq
    have zero := (sum_eq_zero_iff_of_nonneg (fun S _ => pt S)).mp
      (gap.trans (sub_eq_zero.mpr eq.symm))
    have off S (h : S.card ≠ 1) : a S = 0 := by
      by_cases e : S = ∅
      · exact e ▸ const
      · have d : 1 < S.card := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr e); omega
        have strict : ρ^S.card < ρ := by simpa using pow_lt_pow_right_of_lt_one₀ pos lt d
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (zero S (mem_univ _))).resolve_left
          (sub_ne_zero.mpr strict.ne'))
    have W : ∑ S with S.card = 1, a S ^ 2 = 1 := by
      rw [← total]
      exact sum_subset (filter_subset ..) fun S _ h => by simp [off S (by simpa using h)]
    have hn : 0 < n := by
      by_contra en
      have z : n = 0 := by omega
      subst n
      have none (S : Finset (Fin 0)) : a S = 0 := by rw [Subsingleton.elim S ∅]; exact const
      simp [none] at total
    obtain ⟨C,hC⟩ := fkn_theorem
    obtain ⟨i,h|h⟩ := hC n hn f hf 0 (by simpa using W.ge)
    · exact ⟨i,Or.inl (distZero (by simpa using h))⟩
    · exact ⟨i,Or.inr (distZero (by simpa using h))⟩
  · rintro ⟨i,e|e⟩
    · rw [e, ← funext (cubeChi_singleton n i),boolNoiseStab_eq_sum]; simp [boolFourierCoeff_cubeChi]
    · rw [e,boolNoiseStab_eq_sum]
      have cf (S) : boolFourierCoeff n (fun x => -cubeVal (x i)) S =
          -boolFourierCoeff n (cubeChi n {i}) S := by
        simpa using boolFourierCoeff_const_mul (-1) (cubeChi n {i}) S
      simp [cf,boolFourierCoeff_cubeChi]

end BooleanCube
