/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Function
open scoped BigOperators

-- Identity (1) below comes from the edgewise calculation: for real `a, b`,
-- `((a - b) / 2) ^ 2 - ((|a| - |b|) / 2) ^ 2 = max 0 (-(a * b))` (the `loss` step of the proof).
/-- **The loss of edge energy under absolute value is the negative part of endpoint products.**
Let $f$ be a real table on the $n$-bit cube, $g=|f|$, and $x^{\oplus i}$ the point $x$ with
coordinate $i$ flipped. With the influence convention
$\mathrm{Inf}_i[f]=\mathbb{E}_x\big[((f(x)-f(x^{\oplus i}))/2)^2\big]$ and total influence
$\mathrm{I}[f]=\sum_i\mathrm{Inf}_i[f]$:
1. for every coordinate $i$,
   $\mathrm{Inf}_i[f]-\mathrm{Inf}_i[g]=\mathbb{E}_x\max(0,-f(x)f(x^{\oplus i}))$;
2. $\mathrm{I}[f]=\mathrm{I}[g]$ if and only if $f(x)f(x^{\oplus i})\ge0$ for every $x$ and $i$;
3. if $f$ is nowhere zero, then $\mathrm{I}[f]=\mathrm{I}[g]$ if and only if $f>0$ everywhere or
   $f<0$ everywhere.

The loss is thus weighted by the size of the endpoint product, not a count of sign-changing
edges; summing (1) over $i$ gives
$\mathrm{I}[f]-\mathrm{I}[g]=\sum_i\mathbb{E}_x\max(0,-f(x)f(x^{\oplus i}))$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.14, p. 62, which asks for contraction of coordinate
differences and influences under absolute value. The coordinate loss identity, its equality
criterion, and sign rigidity for nowhere-zero tables are proved here. -/
theorem absolute_value_edge_energy_deficit {n : ℕ} (f : BoolCube n → ℝ) :
    let g := fun x => |f x|
    (∀ i, boolInfluence f i-boolInfluence g i=𝔼 x,max 0 (-(f x*f (flipCoord x i)))) ∧
      (boolTotalInfluence f=boolTotalInfluence g ↔ ∀ x i,0≤f x*f (flipCoord x i)) ∧
      ((∀ x, f x≠0) → (boolTotalInfluence f=boolTotalInfluence g ↔
        (∀ x,0<f x) ∨ (∀ x,f x<0))) := by
  classical
  intro g
  have loss i : boolInfluence f i-boolInfluence g i=𝔼 x,max 0 (-(f x*f (flipCoord x i))) := by
    unfold boolInfluence; rw [← expect_sub_distrib]; apply expect_congr rfl; intro x _
    dsimp only [g]; generalize f x=a; generalize f (flipCoord x i)=b
    rcases le_total 0 a with ah|ah <;> rcases le_total 0 b with bh|bh
    · rw [abs_of_nonneg ah,abs_of_nonneg bh,
        max_eq_left (neg_nonpos.mpr (mul_nonneg ah bh))]; ring
    · rw [abs_of_nonneg ah,abs_of_nonpos bh,
        max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ah bh))]; ring
    · rw [abs_of_nonpos ah,abs_of_nonneg bh,
        max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ah bh))]; ring
    · rw [abs_of_nonpos ah,abs_of_nonpos bh,
        max_eq_left (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos ah bh))]; ring
  have nn i : 0≤boolInfluence f i-boolInfluence g i := by
    rw [loss]; exact expect_nonneg fun _ _ => le_max_left ..
  have eq : boolTotalInfluence f=boolTotalInfluence g ↔ ∀ x i,0≤f x*f (flipCoord x i) := by
    rw [← sub_eq_zero]; unfold boolTotalInfluence
    rw [← sum_sub_distrib,sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
    constructor
    · intro h x i; have hi  := h i (mem_univ i)
      rw [loss,expect_eq_sum_div_two_pow,div_eq_zero_iff] at hi
      have v := (sum_eq_zero_iff_of_nonneg (fun y _ => le_max_left 0 (-(f y*f (flipCoord y i))))).mp
        (hi.resolve_right (by positivity)) x (mem_univ _)
      linarith [le_max_right 0 (-(f x*f (flipCoord x i)))]
    · intro h i _; rw [loss]; simp [max_eq_left (neg_nonpos.mpr (h _ _))]
  refine ⟨loss,eq,?_⟩; intro nz; rw [eq]; constructor
  · intro h; have same x i : 0<f x ↔ 0<f (flipCoord x i) := by
      constructor
      · intro px; exact lt_of_not_ge fun neg => (nz _)
          (le_antisymm neg (nonneg_of_mul_nonneg_right (h x i) px))
      · intro pf; exact lt_of_not_ge fun neg => (nz _)
          (le_antisymm neg (nonneg_of_mul_nonneg_left (h x i) pf))
    let x₀ : BoolCube n := fun _ => false
    have reach (s : Finset (Fin n)) (y : BoolCube n) :
        0<f x₀ ↔ 0<f (fun j => if j∈s then y j else false) := by
      induction s using Finset.induction_on with
      | empty => simp [x₀]
      | @insert i s hi ih =>
        rw [ih]; let x : BoolCube n := fun j => if j∈s then y j else false
        by_cases isOn : y i=true
        · have e : (fun j => if j∈insert i s then y j else false)=flipCoord x i := by
            funext j; by_cases ji : j=i <;> simp [flipCoord,x,ji,hi,isOn]
          rw [e]; exact same x i
        · have e : (fun j => if j∈insert i s then y j else false)=x := by
            funext j; by_cases ji : j=i <;> simp_all [x]
          rw [e]
    by_cases pos : 0<f x₀
    · left; intro y; simpa using (reach univ y).mp pos
    · right; intro y; have hy : ¬0<f y := fun z => pos ((reach univ y).mpr (by simpa using z))
      exact lt_of_le_of_ne (le_of_not_gt hy) (nz y)
  · rintro (p|p) x i
    · exact (mul_pos (p _) (p _)).le
    · exact (mul_pos_of_neg_of_neg (p _) (p _)).le

end BooleanCube
