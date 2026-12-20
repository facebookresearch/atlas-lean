/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff
private lemma parity_pair {n} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x*cubeChi n T x=cubeChi n (S∆T) x := by
  have C A : cubeChi n A x=∏ i,if i∈A then cubeVal (x i) else 1 := by
    rw [← prod_filter]; simp [cubeChi]
  simp only [C, ← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases u : i∈S <;> by_cases v : i∈T <;> simp [mem_symmDiff,u,v]

/-- **Fixed small-bias queries transfer disagreement risk for bounded-spectrum learning.**
Take a sign-valued target on uniform $n$-bit strings and a finite nonempty family of sign
hypotheses. Suppose the sums of absolute Fourier coefficients are at most $L$ for the
target and $K$ for each hypothesis. A fixed nonempty finite seed list supplies query
points on which every nonempty parity average has magnitude at most $e\ge0$. For every
hypothesis its query disagreement differs from its uniform error by at most $eLK/2$.
Some hypothesis minimizes query disagreement, and its uniform error is within $eLK$ of
every competitor's. No randomness or runtime bound for finding the minimizer is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Lemma 6.38, p. 157. The lemma controls expectation under a small-bias
distribution. Applying it to the product of target and hypothesis (Fourier 1-norm at most $LK$),
the two-sided risk transfer and the guarantee for the minimizer are proved here. Theorem 6.42,
p. 158, is the related deterministic-learning theorem; its algorithm and time bound are not
formalized. -/
theorem parity_sample_risk_transfer {n : ℕ} {R I : Type*} [Fintype R] [Nonempty R]
    [Finite I] [Nonempty I] (gen : R → BoolCube n) (e L K : ℝ) (ep : 0 ≤ e)
    (bias : ∀ S : Finset (Fin n), S.Nonempty → |𝔼 r,cubeChi n S (gen r)| ≤ e)
    (f : BoolCube n → ℝ) (g : I → BoolCube n → ℝ) (fs : ∀ x,f x=1 ∨ f x= -1)
    (gs : ∀ i x,g i x=1 ∨ g i x= -1) (fL : (∑ S,|boolFourierCoeff n f S|) ≤ L)
    (gK : ∀ i,(∑ S,|boolFourierCoeff n (g i) S|) ≤ K) :
    let loss := fun i x => if f x=g i x then (0:ℝ) else 1
    let obs := fun i => 𝔼 r,loss i (gen r)
    let err := fun i => 𝔼 x,loss i x
    (∀ i,|obs i-err i|≤e*L*K/2) ∧ ∃ i,(∀ j,obs i≤obs j) ∧ ∀ j,err i≤err j+e*L*K := by
  classical
  let _ := Fintype.ofFinite I
  intro loss obs err
  have le (i : I) : |obs i-err i|≤e*L*K/2 := by
    let a := boolFourierCoeff n f; let b := boolFourierCoeff n (g i)
    let χ := cubeChi n
    have prodEq x : f x*g i x = ∑ S,∑ T,a S*b T*χ (S∆T) x := by
      conv_lhs => lhs; rw [← sum_boolFourierCoeff_mul_cubeChi f x]
      conv_lhs => rhs; rw [← sum_boolFourierCoeff_mul_cubeChi (g i) x]
      rw [sum_mul]; apply sum_congr rfl; intro S _; rw [mul_sum]; apply sum_congr rfl; intro T _
      rw [show χ (S∆T) x=χ S x*χ T x from (parity_pair ..).symm]; dsimp only [a,b,χ]; ring
    let Δ U := (𝔼 r,χ U (gen r))-(𝔼 x,χ U x)
    have eb U : |Δ U|≤e := by
      by_cases z : U=∅
      · simpa [Δ,χ,z] using ep
      · have m : (𝔼 x,χ U x)=0 := by rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]; simp [z]
        simpa [Δ,m,χ] using bias U (nonempty_iff_ne_empty.mpr z)
    have diff : (𝔼 r,f (gen r)*g i (gen r))-(𝔼 x,f x*g i x)=∑ S,∑ T,a S*b T*Δ (S∆T) := by
      simp_rw [prodEq,expect_sum_comm, ← mul_expect]; simp [Δ,χ,mul_sub,sum_sub_distrib]
    have corr : |(𝔼 r,f (gen r)*g i (gen r))-(𝔼 x,f x*g i x)| ≤ e*L*K := by
      rw [diff]; calc _ ≤ ∑ S,∑ T,|a S*b T*Δ (S∆T)| :=
                         (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
                      _ ≤ ∑ S,∑ T,|a S| * |b T| * e := sum_le_sum fun S _ =>
                        sum_le_sum fun T _ => by
                         rw [abs_mul,abs_mul]; gcongr; exact eb _
                      _ = ((∑ S,|a S|)*(∑ T,|b T|))*e := by
                         simp_rw [← sum_mul, ← mul_sum]; rw [← sum_mul]
                      _ ≤ _ := by have a0 := sum_nonneg (s := univ) fun S _ => abs_nonneg (a S)
                                  have b0 := sum_nonneg (s := univ) fun T _ => abs_nonneg (b T)
                                  have h := mul_le_mul fL (gK i) b0 (a0.trans fL)
                                  linarith only [mul_le_mul_of_nonneg_right h ep]
    have eq x : loss i x=(1-f x*g i x)/2 := by
      rcases fs x with h|h <;> rcases gs i x with b|b <;> norm_num [loss,h,b]
    dsimp only [obs,err]; simp_rw [eq, ← expect_div,expect_sub_distrib,Fintype.expect_const]
    rw [show ∀ x y : ℝ,(1-x)/2-(1-y)/2= -(x-y)/2 by intros; ring,abs_div,abs_neg]
    simpa using div_le_div_of_nonneg_right corr (by norm_num : (0:ℝ)≤2)
  obtain ⟨i,_,best⟩ := univ.exists_min_image obs univ_nonempty
  refine ⟨le,i,fun j => best j (mem_univ _),?_⟩; intro j
  linarith [(abs_le.mp (le i)).1,(abs_le.mp (le j)).2,best j (mem_univ _)]

end BooleanCube
