/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The two parity classes of the inner product have exact small-bias parameters.**
Encode one $m$-bit argument by a subset $A$, and the other by a word $x$ of signs; their
inner-product sign is $\chi_A(x)$. Condition on this sign being $s\in\{-1,1\}$. For
$m>0$, the normalized conditional bias at frequency $(B,z)$ other than the constant is
$s\chi_B(z)/(2^m+s)$. Thus every nontrivial parity attains the same absolute bias, and
the mod-two inner-product-one support (sign $-1$) has optimal parameter $1/(2^m-1)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.7, p. 164, which asks for the least parity-bias bound for
uniform inputs on the support of the mod-two inner product. The signed coefficients for both
parity classes and their attaining frequencies are computed here for positive half-dimension. -/
theorem inner_product_support_bias {m : ℕ} (hm : 0 < m) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let I := fun (A : Finset (Fin m)) (x : BoolCube m) => if cubeChi m A x = s then (1:ℝ) else 0
    let mass := 𝔼 A, 𝔼 x, I A x
    let bias := fun B z => (𝔼 A, 𝔼 x, I A x * (cubeChi m B x * cubeChi m A z)) / mass
    mass = (1+s/2^m)/2 ∧ (∀ B z, (B ≠ ∅ ∨ z ≠ fun _ => true) →
      bias B z = s*cubeChi m B z/(2^m+s)) ∧
      (∃ B z, (B ≠ ∅ ∨ z ≠ fun _ => true) ∧ |bias B z| = 1/(2^m+s)) := by
  intro I mass bias; let K := cubeChi m; let N := (2:ℝ)^m
  have N1 : 1<N := one_lt_pow₀ (by norm_num) hm.ne'
  have ind A x : I A x = (1+s*K A x)/2 := by
    rcases mul_self_eq_one_iff.mp (cubeChi_mul_self m A x) with h|h <;>
      rcases hs with rfl|rfl <;> norm_num [I,K,h]
  have av S : (𝔼 x, K S x) = if S=∅ then 1 else 0 := by
    rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite]; split_ifs <;> simp
  have ortho A B : (𝔼 x,K A x*K B x) = if A=B then 1 else 0 := by
    rw [← boolFourierCoeff_eq_expect]; exact boolFourierCoeff_cubeChi A B
  have dual z : (𝔼 A,K A z) = if z=(fun _ => true) then 1 else 0 := by
    have h := sum_cubeChi_apply_mul_cubeChi_apply_eq_ite z (fun _ => true)
    have h' : (∑ A,K A z) = if z = (fun _ => true) then 2^m else 0 := by
      simpa [K,cubeChi] using h
    rw [Fintype.expect_eq_sum_div_card]; simp only [Fintype.card_finset,Fintype.card_fin]
    rw [h']; split_ifs <;> simp
  have onehot (B : Finset (Fin m)) (u : Finset (Fin m) → ℝ) :
      (𝔼 A, if A=B then u A else 0)=u B/N := by
    rw [Fintype.expect_eq_sum_div_card]; simp [N]
  have M : mass=(1+s/N)/2 := by
    dsimp only [mass]; simp_rw [ind,← expect_div,expect_add_distrib,← mul_expect,
      Fintype.expect_const,av]; rw [onehot ∅ (fun _ => 1)]; ring
  have coeff B z (non : B≠∅ ∨ z≠fun _ => true) : bias B z=s*K B z/(N+s) := by
    have term A x : I A x*(K B x*K A z)=
        (K A z * K B x + (s*K A z)*(K A x*K B x))/2 := by rw [ind]; ring
    dsimp only [bias]; change (𝔼 A,𝔼 x,I A x*(K B x*K A z))/mass=_
    simp_rw [term,← expect_div,expect_add_distrib,← mul_expect,av,ortho]; rw [M]
    have e A : (s*K A z)*(if A=B then (1:ℝ) else 0) = if A=B then s*K A z else 0 := by
      split_ifs <;> ring
    simp_rw [e,onehot]; rw [← expect_mul,dual]; rcases non with h|h <;> simp [h]
    all_goals field_simp
  refine ⟨M,coeff,?_⟩; let B : Finset (Fin m) := {⟨0,hm⟩}
  have hB : B≠∅ := singleton_ne_empty _
  refine ⟨B,fun _ => true,Or.inl hB,?_⟩; rw [coeff _ _ (Or.inl hB)]
  have den : 0<N+s := by rcases hs with rfl|rfl <;> linarith
  rw [abs_div,abs_of_pos den]; rcases hs with rfl|rfl <;> simp [K,cubeChi,N]

end BooleanCube
