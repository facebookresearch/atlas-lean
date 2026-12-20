/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff

private lemma pairChar {n} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n T x = cubeChi n (S ∆ T) x := by
  have all (R : Finset (Fin n)) : cubeChi n R x = ∏ i, if i ∈ R then cubeVal (x i) else 1 := by
    simp [cubeChi]
  simp_rw [all]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [Finset.mem_symmDiff,s,t]

/-- **A ceiling for biased correlation immunity.** Consider a nonconstant sign function with
nonzero mean on $n$ bits. If it has zero Fourier coefficient at each nonempty frequency of
size at most $k$, then $3(k+1)\le 2n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.2, Theorem 6.25, p. 151, and §6.6, Exercise 6.14, p. 165.
The bound is stated here for nonconstant functions. -/
theorem biased_correlation_immunity_ceiling {n k : ℕ} (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (nc : ∃ x y, f x ≠ f y) (bias : (𝔼 x, f x) ≠ 0)
    (imm : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → boolFourierCoeff n f S = 0) :
    3*(k+1) ≤ 2*n := by
  classical
  let a := boolFourierCoeff n f
  obtain ⟨U,hU,hu⟩ : ∃ U : Finset (Fin n), U.Nonempty ∧ a U ≠ 0 := by
    by_contra! no
    have same x : f x = a ∅ := by
      rw [← sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single ∅]
      · simp [a]
      · intro S _ ne
        rw [show boolFourierCoeff n f S = 0 from no S (nonempty_iff_ne_empty.mpr ne),zero_mul]
      · simp
    obtain ⟨x,y,h⟩ := nc; exact h ((same x).trans (same y).symm)
  by_contra! too
  have large {S : Finset (Fin n)} (hS : S.Nonempty) (non : a S ≠ 0) : k < S.card :=
    lt_of_not_ge (fun h => non (imm _ hS h))
  have notsum {S T : Finset (Fin n)} (hs : S.Nonempty) (ht : T.Nonempty)
      (as' : a S ≠ 0) (at' : a T ≠ 0) : S ∆ T ≠ U := by
    intro e
    have sub : S ∆ T ⊆ Sᶜ ∪ Tᶜ := by
      intro x hx; rcases Finset.mem_symmDiff.mp hx with h|h
      · exact mem_union_right _ (mem_compl.mpr h.2)
      · exact mem_union_left _ (mem_compl.mpr h.2)
    have le := (card_le_card sub).trans (card_union_le ..)
    rw [e,card_compl,card_compl,Fintype.card_fin] at le
    have := large hU hu; have := large hs as'; have := large ht at'
    have sn := card_le_univ S; have tn := card_le_univ T; simp only [Fintype.card_fin] at sn tn
    omega
  let term (S T : Finset (Fin n)) := if S ∆ T = U then a S * a T else 0
  have terms (S T) : term S T =
      (if S = ∅ ∧ T = U then a ∅ * a U else 0) + (if T = ∅ ∧ S = U then a U * a ∅ else 0) := by
    have le : ∅ ∆ T = T := by ext; simp [Finset.mem_symmDiff]
    have re : S ∆ ∅ = S := by ext; simp [Finset.mem_symmDiff]
    by_cases s : S = ∅
    · subst S; dsimp only [term]; rw [le]; by_cases tu : T = U <;> simp [tu,hU.ne_empty.symm]
    · by_cases t : T = ∅
      · subst T; dsimp only [term]; rw [re]; by_cases su : S = U <;> simp [su,s,hU.ne_empty.symm]
      · by_cases z : a S = 0
        · simp [term,s,t,z]
        · by_cases w : a T = 0
          · simp [term,s,t,w]
          · simp [term,s,t,notsum (nonempty_iff_ne_empty.mpr s) (nonempty_iff_ne_empty.mpr t) z w]
  have expand (x) : f x ^ 2 = ∑ S, ∑ T, (a S * a T) * cubeChi n (S ∆ T) x := by
    conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi f x,sq,sum_mul]
    simp_rw [mul_sum, ← pairChar]; apply sum_congr rfl; intro S _
    apply sum_congr rfl; intro T _; dsimp [a]; ring
  have coeff : boolFourierCoeff n (fun x => f x ^ 2) U = ∑ S, ∑ T, term S T := by
    rw [boolFourierCoeff_eq_expect]
    simp only [expand,sum_mul,mul_assoc,expect_sum_comm, ← mul_expect,
      ← boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi,term,mul_ite,mul_one,mul_zero]
  have one : (fun x => f x ^ 2) = fun _ => 1 := funext fun x => by
    rcases sign x with h|h <;> simp [h]
  rw [one,boolFourierCoeff_const] at coeff
  simp only [hU.ne_empty,ite_false] at coeff
  simp_rw [terms, sum_add_distrib, ite_and] at coeff
  simp [Finset.sum_ite_irrel] at coeff
  have na : a ∅ ≠ 0 := by simpa [a, ← expect_eq_boolFourierCoeff_empty] using bias
  exact (mul_ne_zero na hu) (by linarith)

end BooleanCube
