/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Nearly orthogonal parity tests control every point probability.**
Take a nonempty family of $m$ parity labels. If its distinct pairs have absolute mean product
at most $e$, every atom has mass at most $(1+(m-1)e)/m$. With exact orthogonality an atom
attains $1/m$ precisely when its parity vector is orthogonal to the parity vectors at every
other positive-mass input. The probability law need not be uniform on its support.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.28(a), p. 167, asks for orthonormality of the normalized
parity vectors and a lower bound on the number of samples, counting repetitions, for a k-wise
independent multiset. The point-mass bound for an
arbitrary finite probability law with pairwise parity correlations bounded by ε, and the exact
equality criterion at ε=0, are proved here. -/
theorem nearly_orthogonal_parity_atom_bound {n : ℕ} (p : BoolCube n → ℝ) (hp : ∀ x, 0 ≤ p x)
    (mass : ∑ x, p x = 1) (F : Finset (Finset (Fin n))) (ne : F.Nonempty) (e : ℝ)
    (corr : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → |∑ y, p y * cubeChi n S y * cubeChi n T y| ≤ e) :
    let K := fun x y => ∑ S∈F,cubeChi n S x*cubeChi n S y
    (∀ x,p x ≤ (1+(F.card-1:ℝ)*e)/F.card) ∧ (e=0 → ∀ x,p x=1/F.card ↔
      ∀ y,y≠x → 0<p y → K x y=0) := by
  classical
  intro K
  have m : 0<(F.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have diag x : K x x=(F.card:ℝ) := by simp [K,cubeChi_mul_self]
  let H := fun x S T => (cubeChi n S x*cubeChi n T x)*(∑ y,p y*cubeChi n S y*cubeChi n T y)
  have expand x : (∑ y,p y*K x y^2)=∑ S∈F,∑ T∈F,H x S T := by
    dsimp only [K,H]; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [sum_comm]; apply sum_congr rfl; intro T _; apply sum_congr rfl; intro y _; ring
  have self x S : H x S S=1 := by
    dsimp only [H]; simp_rw [mul_assoc (p _),cubeChi_mul_self,mul_one,mass,one_mul]
  have off x S (hs : S∈F) T (ht : T∈F) (nt : T≠S) : |H x S T|≤e := by
    dsimp only [H]; simp only [abs_mul]; rcases cubeChi_eq_one_or_neg_one S x with l|l <;>
      rcases cubeChi_eq_one_or_neg_one T x with r|r <;> simpa [l,r] using corr S hs T ht nt.symm
  have row x S (hs : S∈F) : (∑ T∈F,H x S T) ≤ 1+((F.card:ℝ)-1)*e := by
    rw [←sum_erase_add _ _ hs,self]; have h := sum_le_sum (s := F.erase S)
      (g := fun _ => e) (fun T ht => (le_abs_self _).trans
        (off x S hs T (mem_of_mem_erase ht) (ne_of_mem_erase ht)))
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hs,
      Nat.cast_sub (card_pos.mpr ne),Nat.cast_one] at h
    linarith
  have single x : p x*(F.card:ℝ)^2 ≤ ∑ y,p y*K x y^2 := by
    have h := single_le_sum (s := univ) (f := fun y => p y*K x y^2)
      (fun y _ => mul_nonneg (hp _) (sq_nonneg _)) (mem_univ x)
    rw [diag] at h; exact h
  constructor
  · intro x; have h := sum_le_sum (fun S hs => row x S hs); rw [sum_const,nsmul_eq_mul,←expand] at h
    apply (le_div_iff₀ m).mpr; apply le_of_mul_le_mul_right _ m
    nlinarith only [le_trans (single x) h]
  · rintro rfl x
    have zz S (hs : S∈F) : (∑ T∈F,H x S T)=1 := by
      rw [sum_eq_single S,self]
      · intro T ht neq; exact abs_nonpos_iff.mp (off x S hs T ht neq)
      · simp [hs]
    have iden : (∑ y,p y*K x y^2)=(F.card:ℝ) := by rw [expand]; simp [sum_congr rfl zz]
    rw [←sum_erase_add _ _ (mem_univ x),diag] at iden
    have equival : p x=1/F.card ↔ (∑ y∈univ.erase x,p y*K x y^2)=0 := by
      rw [eq_div_iff m.ne']; constructor <;> intro h
      · nlinarith only [iden,congrArg (· * (F.card:ℝ)) h]
      · apply mul_right_cancel₀ m.ne'; nlinarith only [iden,h]
    rw [equival,sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hp y) (sq_nonneg _)]
    constructor
    · intro all y ny pos
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (all y (mem_erase.mpr ⟨ny,mem_univ _⟩))).resolve_left
         pos.ne')
    · intro all y hy; by_cases z : p y=0
      · simp [z]
      · rw [all y (ne_of_mem_erase hy) (lt_of_le_of_ne (hp _) (Ne.symm z))]; ring

end BooleanCube
