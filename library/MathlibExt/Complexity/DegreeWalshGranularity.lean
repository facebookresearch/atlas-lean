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

private lemma grid {n : ℕ} (k : ℕ) (f : BoolCube n → ℝ)
    (ints : ∀ x, f x ∈ (Int.castRingHom ℝ).range) (deg : MultilinearDegreeLE n f k) :
    ∀ S, (2:ℝ)^k*boolFourierCoeff n f S ∈ (Int.castRingHom ℝ).range := by
  classical
  let Z := (Int.castRingHom ℝ).range
  induction k generalizing f with
  | zero =>
    have eq x : f x = boolFourierCoeff n f ∅ := by
      rw [← sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single ∅]; · simp
      · intro S _ ne; rw [deg S (card_pos.mpr (nonempty_iff_ne_empty.mpr ne)),zero_mul]
      · simp
    intro S; by_cases h : S=∅
    · subst S; simpa [eq (fun _ => true)] using ints (fun _ => true)
    · simp [deg S (card_pos.mpr (nonempty_iff_ne_empty.mpr h))]
  | succ k ih =>
    have nonempty (S : Finset (Fin n)) (hs : S.Nonempty) :
        (2:ℝ)^(k+1)*boolFourierCoeff n f S ∈ Z := by
      obtain ⟨i,hi⟩ := hs; let g x := cubeVal (x i)*(f x-f (flipCoord x i))
      have gi x : g x∈Z := by
        have sign : cubeVal (x i)∈Z := by cases x i <;> simp
        exact Z.mul_mem sign (Z.sub_mem (ints x) (ints _))
      have co (T U : Finset (Fin n)) (h : ∀ x,cubeVal (x i)*cubeChi n T x=cubeChi n U x) :
          boolFourierCoeff n g T = if i∈U then 2*boolFourierCoeff n f U else 0 := by
        have form x : g x*cubeChi n T x = (f x-f (flipCoord x i))*cubeChi n U x := by
          dsimp only [g]; rw [← h x]; ring
        rw [boolFourierCoeff_eq_expect]; simp_rw [form]; rw [← boolFourierCoeff_eq_expect,
          boolFourierCoeff_sub,boolFourierCoeff_comp_flipCoord]; split_ifs <;> ring
      have add (T : Finset (Fin n)) (ne : i∉T) :
          boolFourierCoeff n g T=2*boolFourierCoeff n f (insert i T) := by
        rw [co T (insert i T) (fun x => by rw [cubeChi, cubeChi,prod_insert ne])]; simp
      have zero (T : Finset (Fin n)) (mem : i∈T) : boolFourierCoeff n g T=0 := by
        rw [co T (T.erase i) (fun x => by
          have factor : cubeChi n T x = cubeVal (x i)*cubeChi n (T.erase i) x :=
            (mul_prod_erase T (fun j => cubeVal (x j)) mem).symm
          rw [factor, ← mul_assoc,cubeVal_mul_self,one_mul])]; simp
      have dg : MultilinearDegreeLE n g k := by
        intro T size; by_cases h : i∈T
        · exact zero T h
        · rw [add T h,deg (insert i T) (by rw [card_insert_of_notMem h]; omega),mul_zero]
      have h := ih g gi dg (S.erase i); rw [add (S.erase i) (by simp),insert_erase hi] at h
      convert h using 1; ring
    intro S; by_cases ne : S.Nonempty
    · exact nonempty S ne
    · rw [not_nonempty_iff_eq_empty.mp ne]; let A := (univ : Finset (Finset (Fin n))).erase ∅
      have rest : (∑ T∈A, (2:ℝ)^(k+1)*boolFourierCoeff n f T)∈Z :=
        Z.sum_mem fun T ht => nonempty T (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)
      have total : (∑ T,(2:ℝ)^(k+1)*boolFourierCoeff n f T)∈Z := by
        have e : (∑ T,boolFourierCoeff n f T)=f (fun _ => true) := by
          simpa [cubeChi] using sum_boolFourierCoeff_mul_cubeChi f (fun _ => true)
        rw [← mul_sum,e]; exact Z.mul_mem (Z.pow_mem (by norm_num) _) (ints _)
      have key := Z.sub_mem total rest; rw [← add_sum_erase univ _ (mem_univ ∅)] at key
      change (2:ℝ)^(k+1)*boolFourierCoeff n f ∅ ∈ Z
      simpa only [A,add_sub_cancel_right] using key

/-- **Fourier degree clears the denominators of every Walsh coefficient of a sign table.**
If a cube score takes only the two signs and has no Walsh term above degree $k\ge1$,
then every normalized coefficient is an integer multiple of $2^{1-k}$. Consequently
the sum of their magnitudes is at most $2^{k-1}$. The ambient dimension may be larger
than $k$, and the hypothesis places no bound on a decision tree computing the score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.11(b–c), p. 36, which asks for dyadic granularity and a bound
on the coefficient absolute sum of a sign score of positive degree. The results are proved here
for a positive upper bound on degree, including constant scores. No decision-tree depth
hypothesis is used. -/
theorem degree_walsh_granularity {n k : ℕ} (f : BoolCube n → ℝ) (hk : 0 < k)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (deg : MultilinearDegreeLE n f k) :
    (∀ S, ∃ z : ℤ, (2:ℝ)^(k-1)*boolFourierCoeff n f S=z) ∧
      (∑ S, |boolFourierCoeff n f S|) ≤ (2:ℝ)^(k-1) := by
  let h x := (1-f x)/2; let B := (2:ℝ)^(k-1); have bp : 0<B := by dsimp [B]; positivity
  have co S : boolFourierCoeff n f S = (if S=∅ then 1 else 0)-2*boolFourierCoeff n h S := by
    have form : f= fun x => 1-2*h x := by funext x; dsimp [h]; ring
    conv_lhs => rw [form,boolFourierCoeff_sub,boolFourierCoeff_const,boolFourierCoeff_const_mul]
  have dg : MultilinearDegreeLE n h k := by
    intro S ht; have ne : S≠∅ := by rintro rfl; simp at ht
    have e := co S; rw [deg S ht,ite_eq_right ne] at e; linarith
  have dh := grid k h (fun x => by rcases sign x with e|e <;> norm_num [h,e]) dg
  have shift : B*2=(2:ℝ)^k := by dsimp [B]; rw [← pow_succ,Nat.sub_one_add_one_eq_of_pos hk]
  have all S : ∃ z : ℤ,B*boolFourierCoeff n f S=z := by
    obtain ⟨z,hz⟩ := dh S; change (z:ℝ)=_ at hz
    rw [co,mul_sub,← mul_assoc,shift,← hz]; split_ifs
    · exact ⟨(2:ℤ)^(k-1)-z,by push_cast; dsimp [B]; ring⟩
    · exact ⟨-z,by simp⟩
  refine ⟨all,?_⟩
  have parseval := expect_sq_eq_sum_boolFourierCoeff_sq f
  have one x : f x^2=1 := by rcases sign x with e|e <;> norm_num [e]
  simp only [one,Fintype.expect_const] at parseval
  have le S : |boolFourierCoeff n f S| ≤ B*boolFourierCoeff n f S^2 := by
    obtain ⟨z,hz⟩ := all S; by_cases ne : z=0
    · rw [ne,Int.cast_zero] at hz; simp [(mul_eq_zero.mp hz).resolve_left bp.ne']
    · have hi : (1:ℤ) ≤ |z| := by
        rcases lt_or_gt_of_ne ne with neg|pos
        · rw [abs_of_neg neg]; omega
        · rw [abs_of_pos pos]; omega
      have d : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast hi
      rw [← hz,abs_mul,abs_of_pos bp] at d
      have e := mul_le_mul_of_nonneg_right d (abs_nonneg (boolFourierCoeff n f S));
      rw [one_mul,mul_assoc, ← sq (|boolFourierCoeff n f S|),sq_abs] at e; exact e
  have total := sum_le_sum (s := univ) fun S _ => le S; simpa [← mul_sum,← parseval,B] using total

end BooleanCube
