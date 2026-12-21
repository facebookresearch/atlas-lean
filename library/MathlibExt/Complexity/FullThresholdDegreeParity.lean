/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Only the two full parities need full threshold degree.** In positive dimension a sign
function has a strict sign representation of degree at most $n-1$ exactly when it is neither
the product of all coordinates nor its negative. A strict representation has no ties on the cube.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.10(a–b), p. 135, asks to rule out degree $n-1$ for full parity
and to represent functions other than the two signed full parities. The strict-separator
equivalence in positive dimension is proved here, using the convention of pp. 113–114. -/
theorem lower_degree_threshold_iff_not_parity {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∃ p : BoolCube n → ℝ, MultilinearDegreeLE n p (n-1) ∧ ∀ x, 0 < f x * p x) ↔
      (f ≠ cubeChi n univ ∧ f ≠ fun x => -cubeChi n univ x) := by
  classical
  let χ := cubeChi n univ
  let a := boolFourierCoeff n f univ
  have vals x : f x * χ x = 1 ∨ f x * χ x = -1 := by
    rcases hf x with u|u <;> rcases cubeChi_eq_one_or_neg_one univ x with v|v <;> simp [χ,u,v]
  have norm x : f x * f x = 1 := mul_self_eq_one_iff.mpr (hf x)
  constructor
  · rintro ⟨p,d,sg⟩
    have z := d univ (by rw [card_univ,Fintype.card_fin]; omega)
    have pos := expect_pos (s := univ) (fun x _ => sg x) univ_nonempty
    rw [boolFourierCoeff_eq_expect] at z
    constructor <;> intro e
    · simp only [e,mul_comm (cubeChi n univ _)] at pos; linarith
    · simp only [e,neg_mul,expect_neg_distrib,mul_comm (cubeChi n univ _)] at pos; linarith
  · rintro ⟨pos,neg⟩
    have both (c : ℝ) (ne : f ≠ fun x => c * χ x) : ∃ x, f x * χ x ≠ c := by
      by_contra! eq; apply ne; funext x
      calc f x = f x * (χ x * χ x) := by simp [χ]
           _ = c * χ x := by rw [← mul_assoc,eq]
    have lo := both (-1) (by simpa [χ] using neg)
    have hi := both 1 (by simpa [χ] using pos)
    have mean : a = 𝔼 x, f x * χ x := boolFourierCoeff_eq_expect ..
    have up : a < 1 := mean.trans_lt (expect_lt (s := univ)
      (fun x _ => (vals x).elim (fun e => e.le) (fun e => by rw [e]; norm_num))
      (by obtain ⟨x,h⟩ := hi; exact ⟨x,mem_univ x, by rcases vals x with e|e <;> simp_all⟩))
    have low : -1 < a := (lt_expect (s := univ)
      (fun x _ => (vals x).elim (fun e => by rw [e]; norm_num) (fun e => e.ge))
      (by obtain ⟨x,h⟩ := lo
          exact ⟨x,mem_univ x, by rcases vals x with e|e <;> simp_all⟩)).trans_eq mean.symm
    let p := fun x => f x - a * χ x
    refine ⟨p,?_,fun x => ?_⟩
    · intro S hs
      have e : S = univ := eq_univ_of_card S (by have := card_le_univ S; simp at this ⊢; omega)
      subst S; simp [p,χ,boolFourierCoeff_sub,boolFourierCoeff_const_mul,a]
    · change 0 < f x * (f x - a * χ x)
      rcases vals x with e|e <;>
        nlinarith only [norm x,e,up,low,show f x * (a * χ x) = a * (f x * χ x) by ring]

end BooleanCube
