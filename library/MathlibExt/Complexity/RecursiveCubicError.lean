/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private lemma consAvg {n : ℕ} (f : BoolCube (n + 1) → ℝ) :
    (𝔼 x, f x)=𝔼 b : Bool, 𝔼 y : BoolCube n, f (Fin.cons b y) := by
  simp only [Fintype.expect_eq_sum_div_card,card_boolCube,Fintype.card_bool]; push_cast
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,Fintype.sum_prod_type]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk]; rw [← sum_div,pow_succ]; ring

private lemma cubeJensen {n : ℕ} (v : BoolCube n → ℝ) : |𝔼 y,v y|^3≤𝔼 y,|v y|^3 := by
  let N := (2:ℝ)^n; have pos : 0<N := by dsimp [N]; positivity
  rw [expect_eq_sum_div_two_pow,expect_eq_sum_div_two_pow,abs_div,abs_of_pos pos]
  have b := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (p := (3:ℝ))
    (by norm_num) (fun a _ => abs_nonneg (v a))
  have b' : (∑ y,|v y|)^3≤N^2*(∑ y,|v y|^3) := by
    have e3 (x : ℝ) : x^(3:ℝ)=x^3 := rpow_natCast x 3
    simpa [N,e3,show (3:ℝ)-1=2 by norm_num] using b
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs v univ) 3
  change (|∑ y,v y|/N)^3≤(∑ y,|v y|^3)/N
  rw [div_pow,div_le_div_iff₀ (pow_pos pos _) pos]
  nlinarith only [mul_le_mul_of_nonneg_right (h.trans b') pos.le]


private noncomputable def charge : (n : ℕ) → (BoolCube n → ℝ) → ℝ
  | 0,_ => 0
  | n+1,f => (𝔼 b : Bool,charge n (fun y => f (Fin.cons b y)))+
      |(𝔼 y,f (Fin.cons true y))-(𝔼 y,f (Fin.cons false y))|^3/8

/-- **The recursive cubic error is bounded by the sum of cubed half-differences.**
For a real score on uniform bits, split on the first bit. Average the recursive errors
of its two sections, then add the cube of half the absolute difference of the section
means. With zero cost on the empty word this is at most the sum over coordinates of the
mean cubed absolute half-difference across the corresponding edges. The coefficient one
is sharp already for a single bit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.30(d), p. 378, following the recursion in Theorem 11.78 on
the same page, which asks for a bound by eight times the sum of cubed derivative norms. The
sharper constant one with half-difference derivatives, and its attainment, are proved here. -/
theorem recursive_cubic_error : ∃ D : (n : ℕ) → (BoolCube n → ℝ) → ℝ,
    (∀ f, D 0 f = 0) ∧ (∀ n f, D (n+1) f = (𝔼 b : Bool, D n (fun y => f (Fin.cons b y))) +
      |((𝔼 y, f (Fin.cons true y)) - (𝔼 y, f (Fin.cons false y))) / 2|^3) ∧
      (∀ n f, D n f ≤ ∑ i, 𝔼 x, |(f x - f (flipCoord x i)) / 2| ^ 3) ∧
        D 1 (fun x => cubeVal (x 0)) = 1 ∧
        (∑ i : Fin 1, 𝔼 x : BoolCube 1,
          |(cubeVal (x 0) - cubeVal (flipCoord x i 0)) / 2| ^ 3) = 1 := by
  refine ⟨charge,fun _ => rfl,?_,?_,?_,?_⟩
  · intro n f; simp only [charge,abs_div,div_pow]; norm_num
  · intro n; induction n with
    | zero => intro f; simp [charge]
    | succ n ih =>
      intro f; let h (b : Bool) (y : BoolCube n) := f (Fin.cons b y)
      have head : |((𝔼 y,h true y)-(𝔼 y,h false y))/2|^3≤
          𝔼 x,|(f x-f (flipCoord x 0))/2|^3 := by
        have L := cubeJensen (fun y => (h true y-h false y)/2)
        rw [← expect_div,expect_sub_distrib] at L; apply L.trans_eq
        rw [consAvg]; have e b (y : BoolCube n) : flipCoord (Fin.cons b y) 0=Fin.cons (!b) y := by
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        simp_rw [e]
        conv_rhs => rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
        have t y : |(h false y-h true y)/2|=|(h true y-h false y)/2| := by
          rw [abs_div,abs_div,abs_sub_comm]
        change _= ((𝔼 y,|(h true y-h false y)/2|^3)+(𝔼 y,|(h false y-h true y)/2|^3))/2
        simp_rw [t]; ring
      have e (b : Bool) (y : BoolCube n) i :
          flipCoord (Fin.cons b y) i.succ=Fin.cons b (flipCoord y i) := by
        funext j; refine Fin.cases ?_ (fun k => ?_) j
        · simp [flipCoord,Function.update,(Fin.succ_ne_zero i).symm]
        · by_cases eq : k=i <;> simp [eq,flipCoord,Function.update]
      have tails := expect_le_expect (s := univ) (fun b _ => ih (h b))
      rw [expect_sum_comm] at tails
      have tail i : (𝔼 b, 𝔼 y, |(h b y-h b (flipCoord y i))/2|^3)=
          𝔼 x,|(f x-f (flipCoord x i.succ))/2|^3 := by
        rw [consAvg]; simp_rw [e]; rfl
      simp_rw [tail] at tails; rw [Fin.sum_univ_succ]; dsimp only [charge]
      have hc (u : ℝ) : |u/2|^3=|u|^3/8 := by rw [abs_div,div_pow]; norm_num
      rw [hc] at head
      change (𝔼 b,charge n (h b))+|(𝔼 y,h true y)-(𝔼 y,h false y)|^3/8≤_
      linarith only [head,tails]
  · norm_num [charge,cubeVal,Fin.cons_zero,Fintype.expect_eq_sum_div_card]
  · simp

end BooleanCube
