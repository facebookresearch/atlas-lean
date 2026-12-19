/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeDegree
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def applyMask {n} (J : Finset (Fin n)) (z x : BoolCube n) : BoolCube n :=
  fun i => if i ∈ J then x i else z i
private lemma interChar {n} (U J : Finset (Fin n)) (z x : BoolCube n) :
    cubeChi n U (applyMask J z x) = cubeChi n (U \ J) z * cubeChi n (U ∩ J) x := by
  classical
  unfold cubeChi
  rw [← prod_sdiff (s₁ := U ∩ J) (s₂ := U)
    (f := fun i => cubeVal (applyMask J z x i)) inter_subset_left]
  congr 1
  · rw [show U \ (U ∩ J) = U \ J by ext; simp]; apply prod_congr rfl; intro i hi
    simp [applyMask,(mem_sdiff.mp hi).2]
  · apply prod_congr rfl; intro i hi; simp [applyMask,(mem_inter.mp hi).2]
private lemma average_energy {n} (f : BoolCube n → ℝ) (J S : Finset (Fin n)) :
    (𝔼 z, boolFourierCoeff n (fun x => f (applyMask J z x)) S ^ 2) =
      ∑ U : Finset (Fin n) with U ∩ J = S, boolFourierCoeff n f U ^ 2 := by
  classical
  let c := boolFourierCoeff n f
  let F := univ.filter fun U : Finset (Fin n) => U ∩ J = S
  have expand z : boolFourierCoeff n (fun x => f (applyMask J z x)) S =
      ∑ U ∈ F, c U * cubeChi n (U \ J) z := by
    have r (x) : f (applyMask J z x) = ∑ U, (c U*cubeChi n (U \ J) z)*cubeChi n (U ∩ J) x := by
      rw [← sum_boolFourierCoeff_mul_cubeChi f (applyMask J z x)]; simp [interChar,c,mul_assoc]
    rw [boolFourierCoeff_eq_expect]; simp_rw [r,sum_mul,mul_assoc,expect_sum_comm, ← mul_expect,
      ← boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]; simp [F,sum_filter,mul_ite]
  have inj (U V : Finset (Fin n)) (u : U ∈ F) (v : V ∈ F) (e : U \ J = V \ J) : U=V := by
    have h : U ∩ J = V ∩ J := (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
    ext i; by_cases a : i ∈ J
    · simpa [a] using (Finset.ext_iff.mp h i)
    · simpa [a] using (Finset.ext_iff.mp e i)
  have cross (U V : Finset (Fin n)) (z : BoolCube n) :
      (c U*cubeChi n (U \ J) z)*(c V*cubeChi n (V \ J) z) =
        (c U*c V)*(cubeChi n (U \ J) z*cubeChi n (V \ J) z) := by ring
  simp_rw [expand,sq,sum_mul,mul_sum,cross,expect_sum_comm, ← mul_expect,
    ← boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]
  apply sum_congr rfl; intro U hU; rw [sum_eq_single U]
  · simp [c]
  · intro V hV ne; have dif : U \ J ≠ V \ J := fun e => ne (inj U V hU hV e).symm
    simp [dif]
  · exact fun h => (h hU).elim

/-- **High-degree Fourier weight from shallow half-restrictions.**
Let $f$ have values $\pm1$ on $n$ Boolean inputs, and let $k$ be a natural number. Choose
a uniformly random set of live coordinates, and independently fix the others to fair bits.
The total squared parity correlation of $f$ on sets of size at least
$\max\{2k-1,0\}$ is at most twice
the probability that the restricted function has Fourier degree at least $k$. Here degree
is the largest size of a set with nonzero parity correlation, with zero for empty support.
Fixing coordinates means the restricted table simply ignores their previous values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §4.4, Lemma 4.21, p. 101, using Corollary 3.22, pp. 76–77.
The source states the corresponding bound for $\delta$-random restrictions with $\delta > 0$
and $k \ge 1$, with decision-tree depth in place of degree, weight above degree $3k/\delta$
and factor $3$; the source does not state the degree form, the cutoff $\max\{2k-1,0\}$ or
the factor $2$. -/
theorem restriction_degree_tail {n k : ℕ} (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let g := fun (J : Finset (Fin n)) (z x : BoolCube n) => f (fun i => if i ∈ J then x i else z i)
    (∑ U : Finset (Fin n) with 2*k ≤ U.card+1, boolFourierCoeff n f U ^ 2) ≤
      2*(𝔼 J, 𝔼 z, if k ≤ fourierSupportDegree n (g J z) then (1:ℝ) else 0) := by
  classical
  intro g; let c := boolFourierCoeff n f
  let hit (J U : Finset (Fin n)) : ℝ := if k ≤ (U ∩ J).card then 1 else 0
  have half (U : Finset (Fin n)) (big : 2*k ≤ U.card+1) : 1 ≤ 2*(𝔼 J, hit J U) := by
    have point (J : Finset (Fin n)) : 1 ≤ hit J U + hit Jᶜ U := by
      have h := card_inter_add_card_sdiff U J; rw [show U \ J = U ∩ Jᶜ by ext; simp] at h
      dsimp only [hit]; split <;> split <;> norm_num; omega
    have av := expect_le_expect (s := univ) (fun J _ => point J)
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
    have same : (𝔼 J : Finset (Fin n), hit Jᶜ U) = 𝔼 J, hit J U :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    rw [expect_add_distrib,Fintype.expect_const,same] at av; linarith
  have fixed (J : Finset (Fin n)) : (∑ U, c U^2*hit J U) ≤
      𝔼 z, if k ≤ fourierSupportDegree n (g J z) then (1:ℝ) else 0 := by
    let H := univ.filter fun S : Finset (Fin n) => k ≤ S.card
    have grouped : (∑ U, c U^2*hit J U) = ∑ S ∈ H, 𝔼 z, boolFourierCoeff n (g J z) S^2 := by
      simp_rw [show ∀ S, (𝔼 z, boolFourierCoeff n (g J z) S^2) =
        ∑ U : Finset (Fin n) with U ∩ J = S, c U^2 from fun S => average_energy f J S]
      rw [sum_fiberwise_eq_sum_filter]; simp [H,hit,sum_filter,mul_ite]
    rw [grouped, ← expect_sum_comm]; apply expect_le_expect; intro z _
    split
    · have le := sum_le_univ_sum_of_nonneg (s := H)
        (fun S => sq_nonneg (boolFourierCoeff n (g J z) S))
      rw [← expect_sq_eq_sum_boolFourierCoeff_sq] at le
      have eq x : g J z x ^ 2 = 1 := by
        rcases hf (applyMask J z x) with h|h <;> change f (applyMask J z x)^2 = 1 <;> norm_num [h]
      simpa [eq] using le
    · rename_i h; apply le_of_eq; apply sum_eq_zero; intro S hS
      have lt := (mem_filter.mp hS).2
      by_cases e : boolFourierCoeff n (g J z) S = 0
      · simp [e]
      · have := card_le_fourierSupportDegree n (g J z) e; omega
  have pt (U : Finset (Fin n)) : (if 2*k ≤ U.card+1 then c U^2 else 0) ≤
      2*(𝔼 J, c U^2*hit J U) := by
    rw [← mul_expect]; split
    · rename_i h; have le := mul_le_mul_of_nonneg_left (half U h) (sq_nonneg (c U)); linarith
    · exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
        (expect_nonneg (fun _ _ => by dsimp [hit]; split <;> norm_num)))
  rw [sum_filter]; apply (sum_le_sum (s := univ) (fun U _ => pt U)).trans
  rw [← mul_sum, ← expect_sum_comm]
  exact mul_le_mul_of_nonneg_left (expect_le_expect (fun J _ => fixed J)) (by norm_num)

end BooleanCube
