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

private def bit {n : ℕ} (A : Finset (BoolCube n)) (x : BoolCube n) : ℝ := if x∈A then 1 else 0
private def score {n : ℕ} (A : Finset (BoolCube n)) (x : BoolCube n) : ℝ := if x∈A then 1 else -1

private lemma count {n : ℕ} (A : Finset (BoolCube n)) :
    let M := 2*(n:ℝ)*A.card/(2:ℝ)^n
    boolTotalInfluence (score A) ≤ M ∧ (boolTotalInfluence (score A)=M ↔
      ∀ x ∈ A, ∀ i, flipCoord x i ∉ A) := by
  intro M
  have m : (𝔼 x,bit A x)=(A.card:ℝ)/(2:ℝ)^n := by
    rw [expect_eq_sum_div_two_pow]; congr 1; simp [bit]
  let q (i : Fin n) x := bit A x*bit A (flipCoord x i)
  have q0 i x : 0≤q i x := by dsimp [q,bit]; split_ifs <;> norm_num
  have form i : boolInfluence (score A) i = 2*((A.card:ℝ)/(2:ℝ)^n)-2*(𝔼 x,q i x) := by
    rw [boolInfluence]; have z x : ((score A x-score A (flipCoord x i))/2)^2=
        bit A x+bit A (flipCoord x i)-2*q i x := by dsimp [score,q,bit]; split_ifs <;> norm_num
    simp_rw [z]
    rw [expect_sub_distrib,expect_add_distrib,expect_comp_flipCoord,m, ← mul_expect]; ring
  have id : boolTotalInfluence (score A)=M-2*∑ i,𝔼 x,q i x := by
    simp only [boolTotalInfluence,form,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum,M]; ring
  have non i : 0≤𝔼 x,q i x := expect_nonneg fun x _ => q0 i x
  refine ⟨by rw [id]; linarith [sum_nonneg (s := univ) (fun i _ => non i)],?_⟩
  rw [id]; constructor
  · intro eq x hx i hi; have z : (∑ j,𝔼 x,q j x)=0 := by linarith
    have v := (sum_eq_zero_iff_of_nonneg (fun j _ => non j)).mp z i (mem_univ i)
    have t := (Finset.expect_eq_zero_iff_of_nonneg (fun y _ => q0 i y)).mp v x (mem_univ x)
    simp [q,bit,hx,hi] at t
  · intro h; have z i x : q i x=0 := by by_cases hx : x∈A <;> simp [q,bit,hx,h]
    simp [z]

/-- **Three positive inputs maximize influence exactly by avoiding internal edges.**
For $n\ge3$, a sign rule that is positive on exactly three inputs has total influence at
most $6n/2^n$. The bound is attained and equality means that no two of the three words
differ in exactly one bit. In dimension two every triple has influence one. There is
no triple in dimensions zero and one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.27, p. 63, which asks which rules with three positive inputs
maximize total influence. The exact optimum, the condition on adjacency, and the small-dimension
cases are worked out here. -/
theorem three_accepting_input_boundary (n : ℕ) :
    let I := fun A : Finset (BoolCube n) => boolTotalInfluence (fun x => if x ∈ A then 1 else -1)
    let M := 6 * (n : ℝ) / (2 : ℝ) ^ n
    (3 ≤ n → (∃ A, A.card = 3 ∧ I A = M) ∧ ∀ A, A.card = 3 →
      I A ≤ M ∧ (I A = M ↔ ∀ x ∈ A, ∀ i, flipCoord x i ∉ A)) ∧
      (n = 2 → ∀ A, A.card = 3 → I A = 1) ∧ (n < 2 → ∀ A : Finset (BoolCube n), A.card ≠ 3) := by
  intro I M
  have bound (A : Finset (BoolCube n)) (h : A.card=3) : I A≤M ∧ (I A=M ↔
      ∀ x∈A, ∀ i, flipCoord x i∉A) := by
    have t : I A=boolTotalInfluence (score A) := by
      dsimp only [I]; congr 1
    rw [t]; dsimp only [M]
    simpa only [h,Nat.cast_ofNat,show ∀ a b : ℝ,2*a*3/b=6*a/b by intros; ring] using count A
  refine ⟨?_,?_,?_⟩
  · intro hn; refine ⟨?_,bound⟩
    let C := univ.filter fun x : BoolCube n => cubeChi n univ x=1
    let i : Fin n := ⟨0,by omega⟩
    have chi x : cubeChi n univ (flipCoord x i)= -cubeChi n univ x := by simp [cubeChi_flipCoord]
    have signs x : cubeChi n univ x=1 ∨ cubeChi n univ x= -1 := by
      have := cubeChi_mul_self n univ x; exact (mul_self_eq_one_iff).mp this
    have card : C.card=Cᶜ.card := by
      apply card_equiv (Equiv.ofBijective _ (flipCoord_involutive i).bijective); intro x
      change x∈C ↔ flipCoord x i ∈ Cᶜ; rcases signs x with h|h <;> norm_num [C,chi,h]
    have large : 3≤C.card := by
      have h := card_add_card_compl C; rw [card_boolCube] at h
      have pow : 2^3≤2^n := Nat.pow_le_pow_right (by decide) hn; omega
    obtain ⟨A,sub,h⟩ := exists_subset_card_eq large
    refine ⟨A,h,(bound A h).2.mpr ?_⟩; intro x hx j hy
    have px := (mem_filter.mp (sub hx)).2; have py := (mem_filter.mp (sub hy)).2
    norm_num [cubeChi_flipCoord,px] at py
  · rintro rfl A h
    have size : Aᶜ.card=1 := by rw [card_compl,card_boolCube,h]; decide
    have ind : ∀ x∈Aᶜ,∀ i,flipCoord x i ∉ Aᶜ := by
      obtain ⟨y,e⟩ := card_eq_one.mp size; intro x hx i hy
      rw [e,mem_singleton] at hx hy; exact flipCoord_ne_self x i (hy.trans hx.symm)
    have t := (count Aᶜ).2.mpr ind; rw [size] at t; norm_num at t
    have opposite x : score A x= -score Aᶜ x := by by_cases h : x∈A <;> simp [score,h]
    change boolTotalInfluence (score A)=1; rw [← t]; unfold boolTotalInfluence boolInfluence
    apply sum_congr rfl; intro i _; apply expect_congr rfl; intro x _
    rw [opposite x,opposite (flipCoord x i)]; ring
  · intro hn A h; have t := card_le_univ A; rw [card_boolCube,h] at t
    interval_cases n <;> norm_num at t

end BooleanCube
