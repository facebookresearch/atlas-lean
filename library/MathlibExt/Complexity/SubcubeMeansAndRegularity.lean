/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def fill {n} (J : Finset (Fin n)) (z x : BoolCube n) : BoolCube n :=
  fun i => if i ∈ J then z i else x i
private lemma fixed_char {n} (J T : Finset (Fin n)) (z : BoolCube n) :
    (𝔼 x, cubeChi n T (fill J z x)) = if T ⊆ J then cubeChi n T z else 0 := by
  split_ifs with h
  · have e (x : BoolCube n) : cubeChi n T (fill J z x) = cubeChi n T z :=
      prod_congr rfl fun i hi => by simp [fill,h hi]
    simp_rw [e,Fintype.expect_const]
  · obtain ⟨i,hi,hj⟩ := not_subset.mp h
    have flip (x) : fill J z (flipCoord x i) = flipCoord (fill J z x) i := by
      funext j; by_cases e : j = i <;> by_cases b : j ∈ J <;> simp_all [fill,flipCoord]
    have inv := expect_comp_flipCoord (fun x => cubeChi n T (fill J z x)) i
    simp only [flip,cubeChi_flipCoord,hi,ite_true,expect_neg_distrib] at inv
    linarith

/-- **Regularity and subcube means.** Let $\varepsilon\ge0$. If every nonconstant Fourier
coefficient of degree at most $k$ has magnitude at most $\varepsilon$, fixing at most $k$ bits
changes the uniform mean by at most $2^k\varepsilon$. Conversely, if all such changes are at
most $\varepsilon$, then all those coefficients have magnitude at most $\varepsilon$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Proposition 6.12, pp. 146–147. -/
theorem regularity_subcube_means {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    let reg := ∀ S : Finset (Fin n), S ≠ ∅ → S.card ≤ k → |boolFourierCoeff n f S| ≤ ε
    let gap := fun (J : Finset (Fin n)) (z : BoolCube n) =>
      (𝔼 x : BoolCube n, f (fun i => if i ∈ J then z i else x i)) - 𝔼 x, f x
    (reg → ∀ J : Finset (Fin n), J.card ≤ k → ∀ z, |gap J z| ≤ 2 ^ k * ε) ∧
      ((∀ J : Finset (Fin n), J.card ≤ k → ∀ z, |gap J z| ≤ ε) → reg) := by
  intro reg gap
  let coeff (J S : Finset (Fin n)) := if S ≠ ∅ ∧ S ⊆ J then boolFourierCoeff n f S else 0
  have repr (J : Finset (Fin n)) (z : BoolCube n) :
      gap J z = ∑ S, coeff J S * cubeChi n S z := by
    change (𝔼 x, f (fill J z x)) - _ = _
    conv_lhs => enter [1,2,x]; rw [← sum_boolFourierCoeff_mul_cubeChi f (fill J z x)]
    rw [expect_sum_comm,expect_eq_boolFourierCoeff_empty]
    simp_rw [← mul_expect,fixed_char]
    have single : (∑ S : Finset (Fin n), if S = ∅ then boolFourierCoeff n f ∅ else 0) =
        boolFourierCoeff n f ∅ := by simp
    rw [← single, ← sum_sub_distrib]
    apply sum_congr rfl; intro S _
    by_cases e : S = ∅
    · subst S; simp [coeff]
    · by_cases sub : S ⊆ J <;> simp [e,sub,coeff]
  have chi (S : Finset (Fin n)) (z : BoolCube n) : |cubeChi n S z| = 1 := by
    rcases mul_self_eq_one_iff.mp (cubeChi_mul_self n S z) with h | h <;> simp [h]
  constructor
  · intro h J hj z; rw [repr]
    have bound (S : Finset (Fin n)) : |coeff J S * cubeChi n S z| ≤ if S ⊆ J then ε else 0 := by
      simp only [coeff,abs_mul,chi,mul_one]
      by_cases sub : S ⊆ J
      · by_cases ne : S = ∅
        · simp [ne,hε]
        · simpa [sub,ne] using h S ne ((card_le_card sub).trans hj)
      · simp [sub]
    calc _ ≤ ∑ S, |coeff J S * cubeChi n S z| := abs_sum_le_sum_abs ..
         _ ≤ ∑ S : Finset (Fin n), if S ⊆ J then ε else 0 := sum_le_sum fun S _ => bound S
         _ = 2 ^ J.card * ε := by
           rw [← sum_filter, show univ.filter (· ⊆ J) = J.powerset by ext; simp]
           simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hε
  · intro h S ne hs
    have e : boolFourierCoeff n (gap S) S = boolFourierCoeff n f S := by
      rw [funext (repr S),boolFourierCoeff_sum_mul_cubeChi]; simp [coeff,ne]
    rw [← e,boolFourierCoeff_eq_expect]
    exact (abs_expect_le ..).trans (by
      calc _ ≤ 𝔼 _x : BoolCube n, ε := expect_le_expect (s := univ) (fun x _ => by
           simpa [abs_mul,chi] using h S hs x)
           _ = _ := Fintype.expect_const _)

end BooleanCube
