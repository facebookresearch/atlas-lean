/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma bucket_sum {n m : ℕ} [NeZero m] (j : Fin m) (g : BoolCube n → ℝ) :
    (𝔼 a : Fin n → Fin m, g (fun i => decide (a i = j))) =
      ∑ u : BoolCube n, (∏ i, if u i then (1/(m:ℝ)) else 1-1/m) * g u := by
  classical
  let fiber (u : BoolCube n) i := univ.filter fun z : Fin m => decide (z = j) = u i
  have size (u i) : ((fiber u i).card:ℝ) = if u i then 1 else (m:ℝ)-1 := by
    have pos := NeZero.pos m
    cases e : u i <;> simp [fiber,e,filter_eq',filter_ne',Nat.cast_sub (by omega : 1 ≤ m)]
  have cnt (u) : ((univ.filter (fun a : Fin n → Fin m => (fun i => decide (a i=j)) = u)).card:ℝ) =
      ∏ i, if u i then 1 else (m:ℝ)-1 := by
    have same : univ.filter (fun a : Fin n → Fin m => (fun i => decide (a i=j)) = u) =
        Fintype.piFinset (fiber u) := by ext a; simp [funext_iff,fiber]
    rw [same,Fintype.card_piFinset,Nat.cast_prod]; simp_rw [size]
  rw [Fintype.expect_eq_sum_div_card]; simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have eq (a : Fin n → Fin m) : g (fun i => decide (a i=j)) =
      ∑ u, if (fun i => decide (a i=j)) = u then g u else 0 := by simp
  simp_rw [eq]; rw [sum_comm,div_eq_mul_inv,sum_mul]; apply sum_congr rfl; intro u _
  rw [← sum_filter,sum_const,nsmul_eq_mul,cnt]; have mp : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [show (m:ℝ)^n = ∏ _i : Fin n, (m:ℝ) by simp,
    show (∏ i, if u i then (1:ℝ) else (m:ℝ)-1) * g u * (∏ _i : Fin n, (m:ℝ))⁻¹ =
      ((∏ i, if u i then 1 else (m:ℝ)-1) / (∏ _i : Fin n, (m:ℝ))) * g u by ring, ← prod_div_distrib]
  congr 1; apply prod_congr rfl; intro i _; cases u i <;> simp; field_simp

/-- **Independent noise from random variable identifications.** Fix a sign-valued function
on $n$ bits and a positive bucket count $m$. For each assignment of input coordinates to
buckets and each vector of sign changes, identify all input variables in the same bucket,
with the supplied sign changes. If every resulting $m$-variable function has total influence
at most $A$, then flipping each original bit independently with probability $1/m$ changes
the output with probability at most $A/m$ under the uniform input law. Total influence is
the sum, over coordinates, of the probability that flipping that coordinate changes the sign.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 5.35, pp. 131–132, bounds noise sensitivity for a class closed under
sign changes and variable identification at $0<\delta\le1/2$. Its proof treats reciprocal
noise. The single-function statement with the supplied influence bound on its identifications,
including one bucket, is proved here. -/
theorem random_identification_noise {n m : ℕ} [NeZero m] (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (A : ℝ)
    (bound : ∀ (a : Fin n → Fin m) (z : BoolCube n),
      boolTotalInfluence (fun w : BoolCube m => f (cubeMul z (fun i => w (a i)))) ≤ A) :
    (𝔼 x : BoolCube n, ∑ u : BoolCube n,
      (∏ i, if u i then (1/(m:ℝ)) else 1-1/m) *
        (if f (fun i => if u i then !(x i) else x i) ≠ f x then (1:ℝ) else 0)) ≤ A/m := by
  classical
  have inst : Nonempty (Fin m) := ⟨⟨0,NeZero.pos m⟩⟩
  let err (x u : BoolCube n) := if f (fun i => if u i then !(x i) else x i) ≠ f x then (1:ℝ) else 0
  let V (a : Fin n → Fin m) (z : BoolCube n) (w : BoolCube m) := cubeMul z fun i => w (a i)
  let bit (z : BoolCube n) (a : Fin n → Fin m) (w : BoolCube m) (j : Fin m) :=
    if f (V a z (flipCoord w j)) ≠ f (V a z w) then (1:ℝ) else 0
  have sumBound (z a) : (𝔼 j, 𝔼 w, bit z a w j) ≤ A/m := by
    have h := bound a z
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (∑ j, boolInfluence (fun w => f (V a z w)) j) ≤ A at h
    simpa only [boolInfluence_eq_expect_ite_ne (fun w => sign (V a z w)),bit] using h
  have translate (a w j) : (𝔼 z, bit z a w j) = 𝔼 x, err x (fun i => decide (a i=j)) := by
    let p : BoolCube n := fun i => w (a i)
    have id (z : BoolCube n) : V a z (flipCoord w j) =
        fun i => if decide (a i=j) then !((V a z w) i) else (V a z w) i := by
      funext i; by_cases h : a i = j
      · simp [h,V,cubeMul]; cases z i <;> cases w j <;> rfl
      · simp [h,V,cubeMul]
    simp_rw [bit,id]; change (𝔼 z, err (cubeMul z p) (fun i => decide (a i=j))) = _
    exact expect_comp_cubeMul (fun x => err x (fun i => decide (a i=j))) p
  have all := expect_le_expect (s := univ) (fun a _ =>
    expect_le_expect (s := univ) (fun z _ => sumBound z a))
  simp only [Fintype.expect_const] at all
  calc _ = 𝔼 j : Fin m, 𝔼 x : BoolCube n, 𝔼 a : Fin n → Fin m, err x (fun i => decide (a i=j)) := by
         simp_rw [bucket_sum _ (err _)]; simp [err]
       _ = 𝔼 a, 𝔼 z, 𝔼 j, 𝔼 w, bit z a w j := by
         conv_rhs => enter [2,a]; rw [expect_comm]; enter [2,j]; rw [expect_comm]
         simp_rw [translate]; simp only [Fintype.expect_const]
         conv_rhs => rw [expect_comm]
         apply expect_congr rfl; intro j _; rw [expect_comm]
       _ ≤ _ := all

end BooleanCube
