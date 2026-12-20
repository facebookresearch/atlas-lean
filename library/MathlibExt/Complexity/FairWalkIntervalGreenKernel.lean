/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset

private lemma affine {L : ℕ} (h : ℕ → ℝ) (h0 : h 0 = 0)
    (step : ∀ i, 0 < i → i < L → 2 * h i = h (i - 1) + h (i + 1)) :
    ∀ i ≤ L, h i = i*h 1 := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi; rcases i with _|i
    · simp [h0]
    · rcases i with _|j
      · simp
      · have a := step (j+1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at a
        rw [ih (j+1) (by omega) (by omega), ih j (by omega) (by omega)] at a
        push_cast at a ⊢; linarith

/-- **The inverse of the fair-walk Dirichlet recurrence has a triangular kernel.**
On integer sites $0,\ldots,L$, with $L>0$, prescribe zero at both endpoints. At every
interior site prescribe the excess of the value over the mean of its two neighbors.
For rewards $q_j$, the unique solution on the interval is the sum of $q_j$ times
$2\min(i,j)(L-\max(i,j))/L$. For constant unit reward this solution is $i(L-i)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.22, p. 374, which asks for the mean exit time of a fair walk
between two integer barriers. The explicit Green kernel and the unique solution of the finite
Dirichlet recurrence for arbitrary signed rewards are proved here. This is the recurrence
itself, not a new stopping-time convergence theorem. -/
theorem fair_walk_interval_green_kernel (L : ℕ) (hL : 0 < L) (q : ℕ → ℝ) :
    let G := fun i j : ℕ => 2 * (min i j : ℝ) * ((L:ℝ) - max (i:ℝ) j) / L
    let solve := fun (b : ℕ → ℝ) i => ∑ j ∈ Ioo 0 L, G i j * b j
    let fits := fun (b u : ℕ → ℝ) => u 0 = 0 ∧ u L = 0 ∧
      ∀ i, 0 < i → i < L → u i = b i + (u (i-1)+u (i+1))/2
    fits q (solve q) ∧ (∀ u, fits q u → ∀ i ≤ L, u i = solve q i) ∧
      ∀ i ≤ L, solve (fun _ => 1) i = (i:ℝ) * (L-i) := by
  classical
  intro G solve fits
  have ln : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have delta (i j : ℕ) (hi : 0 < i) :
      2*G i j - G (i-1) j - G (i+1) j = if i=j then 2 else 0 := by
    have prev : ((i-1:ℕ):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
    dsimp only [G]; push_cast; rw [prev]; rcases lt_trichotomy i j with l|e|r
    · have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      have h0 : (i:ℝ) ≤ j := by linarith
      have h1 : (i:ℝ)-1 ≤ j := by linarith
      simp only [min_eq_left h0, min_eq_left h1,min_eq_left h,max_eq_right h0,max_eq_right h1,
        max_eq_right h,ite_eq_right l.ne]; ring
    · subst j; simp only [min_self,max_self,ite_true,min_eq_left (by linarith : (i:ℝ)-1 ≤ i),
        max_eq_right (by linarith : (i:ℝ)-1 ≤ i), min_eq_right (by linarith : (i:ℝ) ≤ i+1),
        max_eq_left (by linarith : (i:ℝ) ≤ i+1)]; field_simp; ring
    · have h : (j:ℝ) ≤ (i:ℝ)-1 := by
        rw [← prev]; exact_mod_cast (show j ≤ i-1 by omega)
      have h0 : (j:ℝ) ≤ i := by linarith
      have h1 : (j:ℝ) ≤ i+1 := by linarith
      simp only [min_eq_right h0,min_eq_right h,min_eq_right h1,max_eq_left h0,max_eq_left h,
        max_eq_left h1,ite_eq_right r.ne']; ring
  have fit (b : ℕ → ℝ) : fits b (solve b) := by
    refine ⟨by simp [solve,G], ?_, ?_⟩
    · apply sum_eq_zero; intro j hj
      simp [G,max_eq_left (by exact_mod_cast (mem_Ioo.mp hj).2.le : (j:ℝ) ≤ L)]
    · intro i hi il
      have eq : 2*solve b i - solve b (i-1) - solve b (i+1) = 2*b i := by
        dsimp only [solve]
        simp_rw [mul_sum, ← sum_sub_distrib, ← mul_assoc, ← sub_mul,delta i _ hi,ite_mul,zero_mul]
        simp [hi,il]
      linarith
  have uniq (b u : ℕ → ℝ) (hu : fits b u) i (hi : i ≤ L) : u i = solve b i := by
    let h k := u k - solve b k
    have aff := affine (L := L) h (by simp [h,hu.1,(fit b).1]) (fun k hk kl => by
      dsimp [h]; linarith only [hu.2.2 k hk kl,(fit b).2.2 k hk kl])
    have last := aff L le_rfl; dsimp [h] at last; rw [hu.2.1,(fit b).2.1,sub_self] at last
    have z := (mul_eq_zero.mp last.symm).resolve_left ln
    apply sub_eq_zero.mp; simpa only [z,mul_zero,h] using aff i hi
  refine ⟨fit q, uniq q, fun i hi => (uniq (fun _ => 1) (fun j => (j:ℝ)*((L:ℝ)-j)) ?_ i hi).symm⟩
  refine ⟨by simp,by simp,?_⟩; intro j hj _
  dsimp only; rw [Nat.cast_sub (by omega)]; push_cast; ring

end MathlibExt.Probability
