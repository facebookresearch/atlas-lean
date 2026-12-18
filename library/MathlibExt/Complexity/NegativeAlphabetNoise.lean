/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

/-- **Negative noise on a uniform alphabet excludes the old symbol at the endpoint.**
Fix a finite alphabet of size $m\ge2$ and a parameter $-1/(m-1)\le r\le1$.
The transition from $a$ to $b$ has mass $(1-r)/m$, plus $r$ when the symbols agree.
Each row is a probability law. At the lower endpoint it is uniform off $a$. On words of
length $n$, independent transitions give a symmetric joint law with uniform starting word.
For a score expanded in products of symbol functions, one constant and the others of mean
zero, the multiplier of a term with $k$ nonconstant positions is $r^k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12(a–e), p. 236. Part (a) asks for the transition
formula, which is written out here; parts (b)–(e) state the validity range, the symmetry, the
endpoint law and the spectral formula of Proposition 8.28 (p. 214), and leave their proofs as
exercises, which are derived here. -/
theorem negative_alphabet_noise {A : Type*} [Fintype A] [DecidableEq A]
    (hm : 2 ≤ Fintype.card A) (n : ℕ) (r : ℝ) :
    let m : ℝ := Fintype.card A
    let K := fun a b : A => (if a = b then r else 0) + (1-r)/m;
    -(m-1)⁻¹ ≤ r → r ≤ 1 →
      (∀ a b, 0 ≤ K a b) ∧ (∀ a, (∑ b, K a b) = 1) ∧
      (r = -(m-1)⁻¹ → ∀ a b, K a b = if a=b then 0 else (m-1)⁻¹) ∧
      (∀ x y : Fin n → A, (m^n)⁻¹ * ∏ i, K (x i) (y i) = (m^n)⁻¹ * ∏ i, K (y i) (x i)) ∧
      ∀ (o : A) (φ : A → A → ℝ) (_ : ∀ a, φ o a = 1)
        (_ : ∀ j ≠ o, (∑ a, φ j a) = 0) (c : (Fin n → A) → ℝ) (x : Fin n → A),
        (∑ y : Fin n → A, (∏ i, K (x i) (y i)) * ∑ j, c j * ∏ i, φ (j i) (y i)) =
          ∑ j, c j * r^((univ.filter fun i => j i ≠ o).card) * ∏ i, φ (j i) (x i) := by
  classical
  intro m K low high
  have m2 : (2:ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm
  have mp : 0<m := by linarith
  have dp : 0<m-1 := by linarith
  have row a : (∑ b, K a b)=1 := by
    have x0 : (Fintype.card A : ℝ)=m := rfl
    simp [K,sum_add_distrib,x0]; field_simp; ring
  refine ⟨?_,row,?_,?_,?_⟩
  · intro a b; dsimp only [K]; split_ifs
    · have h := (div_le_iff₀ dp).mp (show -1/(m-1) ≤ r by simpa [div_eq_mul_inv] using low)
      apply (nonneg_of_mul_nonneg_left (b := m) _ mp); field_simp; nlinarith only [h]
    · exact add_nonneg le_rfl (div_nonneg (sub_nonneg.mpr high) mp.le)
  · intro eq a b; dsimp only [K]; rw [eq]; split_ifs <;> field_simp <;> ring
  · intro x y; congr 1; apply prod_congr rfl; intro i _; simp only [K,eq_comm (a := x i)]
  · intro o φ unit centered c x
    have one (a j : A) : (∑ b, K a b*φ j b)=(if j=o then 1 else r)*φ j a := by
      dsimp only [K]; simp_rw [add_mul,ite_mul,zero_mul]; rw [sum_add_distrib, ← mul_sum]
      by_cases h : j=o
      · subst j; have eq : (Fintype.card A : ℝ)=m := rfl
        simp [unit,eq]; field_simp; ring
      · simp [h,centered j h]
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    calc
      _ = c j * ∑ y : Fin n → A, ∏ i, K (x i) (y i)*φ (j i) (y i) := by
        rw [mul_sum]; apply sum_congr rfl; intro y _; rw [prod_mul_distrib]; ring
      _ = c j * ∏ i, (if j i=o then 1 else r)*φ (j i) (x i) := by
        rw [← Fintype.prod_sum (fun i b => K (x i) b*φ (j i) b)]; simp_rw [one]
      _ = _ := by
        rw [prod_mul_distrib]
        have H : (∏ i, if j i=o then 1 else r)=r^((univ.filter fun i => j i≠o).card) := by
          simp only [← prod_const,prod_filter]
          apply prod_congr rfl; intro i _; split_ifs <;> simp_all
        rw [H]; ring

end MathlibExt.Complexity
