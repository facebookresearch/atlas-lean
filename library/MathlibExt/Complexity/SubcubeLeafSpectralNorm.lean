/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def replaceBits {n : ℕ} (J : Finset (Fin n)) (z x : BoolCube n) : BoolCube n :=
  fun i => if i ∈ J then x i else z i
private lemma kept {n} (f : BoolCube n → ℝ) {S J : Finset (Fin n)} (sub : S ⊆ J) :
    (𝔼 z, boolFourierCoeff n (fun x => f (replaceBits J z x)) S) = boolFourierCoeff n f S := by
  let sw (p : BoolCube n × BoolCube n) := (replaceBits J p.2 p.1, replaceBits J p.1 p.2)
  have inv : Function.Involutive sw := by
    intro p; apply Prod.ext <;> funext i <;> by_cases h : i ∈ J <;> simp [sw,replaceBits,h]
  let e : (BoolCube n × BoolCube n) ≃ (BoolCube n × BoolCube n) := inv.toPerm sw
  have chi z x : cubeChi n S (replaceBits J z x) = cubeChi n S x := by
    apply prod_congr rfl; intro i hi; simp [replaceBits,sub hi]
  simp only [boolFourierCoeff_eq_expect]; rw [expect_comm]
  have prod := expect_product (univ : Finset (BoolCube n)) (univ : Finset (BoolCube n))
    (fun p : BoolCube n × BoolCube n => f (replaceBits J p.2 p.1) * cubeChi n S p.1)
  rw [← prod,univ_product_univ]
  calc _ = 𝔼 p : BoolCube n × BoolCube n, f p.1 * cubeChi n S p.1 := by
             apply Fintype.expect_equiv e; intro p; exact congrArg (_ * ·) (chi p.2 p.1).symm
       _ = _ := by rw [← univ_product_univ,expect_product]; simp
private lemma subcube_norm {n} (A : Finset (Fin n)) (v : BoolCube n) :
    (∑ S, |boolFourierCoeff n (fun x => if ∀ i ∈ A, x i = v i then 1 else 0) S|) = 1 := by
  classical
  let c (S : Finset (Fin n)) := if S ⊆ A then cubeChi n S v / 2^A.card else 0
  have expand x : (∑ S, c S * cubeChi n S x) = if ∀ i ∈ A, x i = v i then 1 else 0 := by
    dsimp only [c]; simp only [ite_mul,zero_mul, ← sum_filter]
    rw [show univ.filter (fun S => S ⊆ A) = A.powerset by ext; simp]
    simp only [div_mul_eq_mul_div, ← sum_div,cubeChi, ← prod_mul_distrib, ← prod_one_add]
    by_cases h : ∀ i ∈ A, x i = v i
    · have eq : (∏ i ∈ A, (1+cubeVal (v i)*cubeVal (x i))) = 2^A.card := by
        calc _ = ∏ _i ∈ A, (2:ℝ) := by
               apply prod_congr rfl; intro i hi; rw [h i hi,cubeVal_mul_self]; norm_num
             _ = _ := by simp
      rw [eq,ite_eq_left h]; simp
    · obtain ⟨i,hx⟩ := not_forall.mp h; obtain ⟨hi,e⟩ := not_imp.mp hx
      have eq : 1+cubeVal (v i)*cubeVal (x i)=0 := by cases a : v i <;> cases b : x i <;> simp_all
      rw [ite_eq_right h,prod_eq_zero hi eq,zero_div]
  have coeff S : boolFourierCoeff n (fun x => if ∀ i ∈ A, x i = v i then 1 else 0) S = c S := by
    rw [← show (fun x => ∑ S, c S*cubeChi n S x) = _ from funext expand,
      boolFourierCoeff_sum_mul_cubeChi]
  simp_rw [coeff]; have ab S : |cubeChi n S v| = 1 := by
    rcases cubeChi_eq_one_or_neg_one S v with h|h <;> simp [h]
  simp only [c,apply_ite abs,abs_zero,abs_div,ab,
    abs_of_nonneg (show 0 ≤ (2:ℝ)^A.card by positivity), ← sum_filter]
  rw [show univ.filter (fun S => S ⊆ A) = A.powerset by ext; simp]; simp

/-- **Restriction leaf counts bound the weighted Fourier norm.**
Let $f$ be a real-valued function on $n$ Boolean coordinates. A uniform seed in a finite
set chooses the live coordinates $J$; independently fix every other coordinate to a
uniform bit. Suppose each resulting function is a sum of $L$ weighted subcube indicators.
A subcube specifies a pattern on some coordinates, and each real weight has magnitude at
most one. Then the sum over parity sets $S$ of $|\widehat f(S)|\Pr[S\subseteq J]$ is at
most the expected $L$, where a Fourier coefficient is uniform parity correlation. This
applies to the leaves of restricted sign-valued decision trees, even when $L$ varies with
the restriction. If every parity set of size at most $k$ survives with probability at least
$a$, then $a$ times the Fourier norm on these levels obeys the same bound. With independent
retention at rate $\delta$, the survival weights are $\delta^{|S|}$. For an empty seed set
all seed averages and weights are taken as zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Lemma 4.23, p. 102, bounds the weighted Fourier one-norm of a sign function
under independent random restrictions by an expected decision-tree-depth quantity. Theorem
4.24 uses it for bounded-width DNFs. The finite term-count bound for real labels and the
supplied live-set law is proved here. -/
theorem subcube_leaf_spectral_norm {n : ℕ} {R : Type*} [Fintype R]
    (f : BoolCube n → ℝ) (live : R → Finset (Fin n)) (L : R → BoolCube n → ℕ)
    (A : ∀ r z, Fin (L r z) → Finset (Fin n)) (pattern : ∀ r z, Fin (L r z) → BoolCube n)
    (w : ∀ r z, Fin (L r z) → ℝ) (small : ∀ r z j, |w r z j| ≤ 1)
    (cover : ∀ r z (x : BoolCube n), f (fun i => if i ∈ live r then x i else z i) =
      ∑ j, w r z j * (if ∀ i ∈ A r z j, x i = pattern r z j i then 1 else 0)) :
    let survival := fun S : Finset (Fin n) => 𝔼 r, if S ⊆ live r then (1:ℝ) else 0
    (∑ S, |boolFourierCoeff n f S| * survival S) ≤ (𝔼 r, 𝔼 z, (L r z : ℝ)) ∧
      ∀ k (a : ℝ), (∀ S : Finset (Fin n), S.card ≤ k → a ≤ survival S) →
        a * (∑ S : Finset (Fin n) with S.card ≤ k, |boolFourierCoeff n f S|) ≤
          𝔼 r, 𝔼 z, (L r z : ℝ) := by
  classical
  intro survival
  let g r z x := f (replaceBits (live r) z x)
  have norm (r z) : (∑ S, |boolFourierCoeff n (g r z) S|) ≤ L r z := by
    let term j (x : BoolCube n) : ℝ := if ∀ i ∈ A r z j, x i = pattern r z j i then 1 else 0
    have split S : boolFourierCoeff n (g r z) S = ∑ j, w r z j * boolFourierCoeff n (term j) S := by
      have gs x : g r z x = ∑ j, w r z j * term j x := cover r z x
      simp only [boolFourierCoeff_eq_expect,gs,sum_mul,mul_assoc,expect_sum_comm, ← mul_expect]
    simp_rw [split]; apply (sum_le_sum (s := univ) (fun S _ => abs_sum_le_sum_abs _ _)).trans
    rw [sum_comm]; simp only [abs_mul, ← mul_sum]
    simp_rw [show ∀ j, (∑ S, |boolFourierCoeff n (term j) S|)=1 from fun j => subcube_norm _ _]
    simpa using sum_le_sum (s := univ) (fun j _ => small r z j)
  have one (r S) : |boolFourierCoeff n f S| *(if S ⊆ live r then 1 else 0) ≤
      𝔼 z, |boolFourierCoeff n (g r z) S| := by
    by_cases h : S ⊆ live r
    · rw [ite_eq_left h,mul_one, ← kept f h]; exact abs_expect_le _ _
    · rw [ite_eq_right h,mul_zero]; exact expect_nonneg fun _ _ => abs_nonneg _
  have bound : (∑ S, |boolFourierCoeff n f S| * survival S) ≤ 𝔼 r, 𝔼 z, (L r z : ℝ) := by
    dsimp only [survival]; simp_rw [mul_expect]; rw [← expect_sum_comm]; apply expect_le_expect
    intro r _; apply (sum_le_sum (s := univ) fun S _ => one r S).trans
    rw [← expect_sum_comm]; exact expect_le_expect (fun z _ => norm r z)
  refine ⟨bound,?_⟩; intro k a lower; apply le_trans _ bound; rw [mul_sum]
  apply (sum_le_sum (s := univ.filter (fun S : Finset (Fin n) => S.card ≤ k))
    (fun S h => mul_le_mul_of_nonneg_right (lower S (mem_filter.mp h).2) (abs_nonneg _))).trans
  simp_rw [mul_comm (survival _)]; apply sum_le_univ_sum_of_nonneg; intro S
  exact mul_nonneg (abs_nonneg _) (expect_nonneg fun _ _ => by split <;> norm_num)

end BooleanCube
