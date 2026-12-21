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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Interval

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma subcube_top {n} (a : Finset (Fin n) → ZMod 2) (f : Finset (Fin n) → Bool)
    (rep : ∀ T, (if f T then (1 : ZMod 2) else 0) = ∑ U ∈ T.powerset, a U) (S : Finset (Fin n)) :
    a S = ((S.powerset.filter (fun T => f T)).card : ZMod 2) := by
  classical
  rw [natCast_card_filter]; simp_rw [rep]
  have outer : ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, a U =
      ∑ U ∈ S.powerset, ∑ T ∈ Icc U S, a U := by
    calc _ = ∑ T ∈ S.powerset, ∑ U ∈ S.powerset, if U ⊆ T then a U else 0 := by
           apply sum_congr rfl; intro T ht
           rw [← sum_filter,show S.powerset.filter (· ⊆ T) = T.powerset by
             ext U; simp only [mem_filter,mem_powerset]; exact and_iff_right_of_imp
               (fun h => h.trans (mem_powerset.mp ht))]
         _ = _ := by
           rw [sum_comm]; apply sum_congr rfl; intro U _
           rw [← sum_filter,show S.powerset.filter (U ⊆ ·) = Icc U S by ext; simp [and_comm]]
  rw [outer,sum_eq_single S]
  · simp
  · intro U hu ne; rw [sum_const,nsmul_eq_mul,card_Icc_finset (mem_powerset.mp hu),Nat.cast_pow]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,ne⟩)
    simp [show (2 : ZMod 2) = 0 by decide,show S.card-U.card ≠ 0 by omega]
  · simp

private lemma restrictChar {n} (S U : Finset (Fin n)) :
    (∑ T ∈ S.powerset, cubeChi n U (fun i => decide (i ∉ T))) =
      if U ⊆ Sᶜ then (2:ℝ)^S.card else 0 := by
  let b (i : Fin n) : ℝ := if i ∈ U then -1 else 1
  have val T : cubeChi n U (fun i => decide (i ∉ T)) = ∏ i ∈ T,b i := by
    have eq i : cubeVal (decide (i ∉ T)) = if i ∈ T then -1 else 1 := by
      by_cases h : i ∈ T <;> simp [h]
    simp only [cubeChi,eq,b, ← prod_filter,filter_mem_eq_inter,prod_const,inter_comm U T]
  simp_rw [val]; rw [← prod_one_add]; split_ifs with sub
  · calc _ = ∏ _i ∈ S,(2:ℝ) := prod_congr rfl fun i hi => by
           have ne : i ∉ U := fun h => (mem_compl.mp (sub h)) hi; norm_num [b,ne]
         _ = _ := prod_const _
  · obtain ⟨i,hin,out⟩ := not_subset.mp sub
    exact prod_eq_zero (show i ∈ S by simpa using out) (by simp [b,hin])

private lemma signSum {I : Type*} (A : Finset I) (g : I → Bool) :
    (∑ t ∈ A,cubeVal (g t)) = 2*((A.filter (fun t => g t=true)).card:ℝ)-A.card := by
  have bit t : cubeVal (g t) = 2*(if g t then (1:ℝ) else 0)-1 := by cases g t <;> norm_num
  simp only [bit,sum_sub_distrib, ← mul_sum, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- **A bent truth table on at least four bits has binary degree at most half its arity.**
Let $m\ge2$ and suppose the sign encoding of a Boolean function on $2m$ bits has Fourier
coefficients all of magnitude $2^{-m}$. Mark a subset of input positions by giving those
positions negative signs. In the binary multilinear polynomial expressing the output bit
on these marked-subset inputs, every coefficient on more than $m$ positions is zero.
The bit is one for the positive output sign and zero for the negative sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Definition 6.26, p. 151, defines bentness and Proposition 6.21, p. 149,
gives binary interpolation. Exercise 6.13, p. 165, asks for the half-arity binary degree bound
for bent functions on more than two bits. The bound is proved here. -/
theorem bent_binary_degree (m : ℕ) (hm : 2 ≤ m) (f : BoolCube (2 * m) → Bool)
    (a : Finset (Fin (2 * m)) → ZMod 2)
    (flat : ∀ U, |boolFourierCoeff (2 * m) (fun x => cubeVal (f x)) U| = 1 / (2 : ℝ) ^ m)
    (rep : ∀ T : Finset (Fin (2 * m)),
      (if f (fun i => decide (i ∉ T)) then (1:ZMod 2) else 0) = ∑ U ∈ T.powerset,a U) :
    ∀ S, m < S.card → a S=0 := by
  classical
  let g := fun x => cubeVal (f x); let w (T : Finset (Fin (2 * m))) i := decide (i ∉ T)
  let pos U := decide (0 ≤ boolFourierCoeff (2 * m) g U)
  have scale U : (2:ℝ)^m*boolFourierCoeff (2 * m) g U=cubeVal (pos U) := by
    have h := flat U; change |boolFourierCoeff (2 * m) g U| = _ at h
    by_cases yes : 0 ≤ boolFourierCoeff (2 * m) g U
    · have e : pos U=true := by simp [pos,yes]
      rw [e]; change _ = 1; rw [abs_of_nonneg yes] at h; rw [h]; field_simp
    · have e : pos U=false := by simp [pos,yes]
      rw [e]; change _ = -1; rw [abs_of_neg (lt_of_not_ge yes)] at h; field_simp at h; linarith
  intro S gt
  let D := S.card; let C := (S.powerset.filter (fun T => f (w T))).card
  let A := (Sᶜ.powerset.filter (fun U => pos U=true)).card
  have eq : (2:ℝ)^m * (2*C-2^D) = 2^D*(2*A-2^(2*m-D)) := by
    have lhs x : (2:ℝ)^m*g x = ∑ U,cubeVal (pos U)*cubeChi (2 * m) U x := by
      conv_lhs => rw [← sum_boolFourierCoeff_mul_cubeChi g x,mul_sum]
      apply sum_congr rfl; intro U _; rw [← mul_assoc,scale]
    have total := sum_congr (s₁ := S.powerset) rfl fun T _ => lhs (w T)
    rw [← mul_sum] at total
    simp only [g,signSum,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at total
    rw [sum_comm] at total
    simp only [w, ← mul_sum,restrictChar,mul_ite,mul_zero, ← sum_filter] at total
    rw [show univ.filter (· ⊆ Sᶜ) = Sᶜ.powerset by ext; simp, ← sum_mul,signSum,
      card_powerset,card_compl,
      Fintype.card_fin] at total; push_cast at total; dsimp only [D,C,A]; linarith only [total]
  have d0 : m < D := gt
  have d1 : D ≤ 2*m := by simpa [D] using card_le_univ S
  have h1 : (2:ℝ)^D = 2^m*2^(D-m) := by rw [← pow_add]; congr 1; omega
  have h2 : (2:ℝ)^(D-m)*2^(2*m-D)=2^m := by rw [← pow_add]; congr 1; omega
  have calcEq : 2*C+2^m = (2:ℝ)^D + 2*2^(D-m)*A := by
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^m ≠ 0)
    linear_combination eq - (2:ℝ)^m*h2 + (2*A-2^(2*m-D))*h1
  have natEq : 2*C+2^m = 2^D+2*2^(D-m)*A := by exact_mod_cast calcEq
  have div4 (k : ℕ) (lo : 2 ≤ k) : 4 ∣ 2^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo; simp [pow_add]
  have even : 2 ∣ C := by
    have p := div4 m hm; have q := div4 D (by omega)
    have z : 2 ∣ 2^(D-m) := dvd_pow_self _ (by omega)
    obtain ⟨z,hz⟩ := z
    have four : 2*2^(D-m)*A = 4*(z*A) := by rw [hz]; ring
    rw [four] at natEq; omega
  rw [subcube_top a (fun T => f (w T)) rep S,ZMod.natCast_eq_zero_iff]; exact even

end BooleanCube
