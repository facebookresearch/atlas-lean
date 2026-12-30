/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem middlePositive (A B x y : ℝ) (hx : 0 < x) (hy : 0 < y) {l m h : ℕ}
    (lm : l ≤ m) (mh : m ≤ h) (left : 0 < A * x ^ l + B * y ^ l)
    (right : 0 < A * x ^ h + B * y ^ h) :
    0<A*x^m+B*y^m := by
  let r := x/y; have pr : 0<r := div_pos hx hy
  have id j : A*x^j+B*y^j=(A*r^j+B)*y^j := by
    dsimp only [r]; rw [div_pow]; field_simp
  rw [id] at left right ⊢
  have a := pos_of_mul_pos_left left (pow_nonneg hy.le _)
  have b := pos_of_mul_pos_left right (pow_nonneg hy.le _)
  apply mul_pos _ (pow_pos hy _)
  rcases le_total r 1 with v|v
  · have lo := pow_le_pow_of_le_one pr.le v lm; have hi := pow_le_pow_of_le_one pr.le v mh
    rcases le_total A 0 with u|u
    · linarith only [a,mul_le_mul_of_nonpos_left lo u]
    · linarith only [b,mul_le_mul_of_nonneg_left hi u]
  · have lo := pow_le_pow_right₀ v lm; have hi := pow_le_pow_right₀ v mh
    rcases le_total A 0 with u|u
    · linarith only [b,mul_le_mul_of_nonpos_left hi u]
    · linarith only [a,mul_le_mul_of_nonneg_left lo u]

/-- **Three hidden request regimes can interrupt and restore a cyclic desk-order preference.**
Choose one demand regime and keep it. Each request independently names one of three desks
according to the regime. A named desk moves to the front of the list. After $n$ warm-up
requests, compare the expected search cost of the next request for two starting lists
that interchange adjacent desks $i$ and $i+1$, with desk indices taken modulo three.
Their initial order survives only when every warm-up used the third desk. Thus a positive
$E_i(n)$ below favors putting $i$ first. A clockwise cycle requires all three signs to
be strictly positive. No such cycle exists after zero or one warm-up. For a mixture of
two regimes with positive rates, the depths exhibiting a cycle contain every integer
between any two of their members. The sign implications also hold for unnormalized
weights. With three strictly positive normalized regimes, however, the cycle can be
present, broken by a strictly opposite preference, and restored at consecutive depths.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent requests conditional on a
demand regime. The interval property and the earliest interrupted cycle are proved here. -/
theorem interrupted_desk_order_cycle :
    let E := fun {s : ℕ} (w : Fin s → ℝ) (p : Fin s → Fin 3 → ℝ) (n : ℕ) (i : Fin 3) =>
      ∑ j,w j*(p j i-p j (i+1))*p j (i+2)^n
    let cycle := fun {s : ℕ} (w : Fin s → ℝ) (p : Fin s → Fin 3 → ℝ) n => ∀ i,0<E w p n i
    (∀ s (w : Fin s → ℝ) (p : Fin s → Fin 3 → ℝ),¬cycle w p 0 ∧ ¬cycle w p 1) ∧
      (∀ (w : Fin 2 → ℝ) (p : Fin 2 → Fin 3 → ℝ),(∀ j i,0<p j i) →
        ∀ l m h : ℕ,l≤m → m≤h → cycle w p l → cycle w p h → cycle w p m) ∧
      ∃ (w : Fin 3 → ℝ) (p : Fin 3 → Fin 3 → ℝ),(∀ j,0<w j ∧ (∀ i,0<p j i) ∧ ∑ i,p j i=1) ∧
        (∑ j,w j)=1 ∧ cycle w p 2 ∧ E w p 3 0<0 ∧ cycle w p 4 := by
  intro E cycle
  have nz {s : ℕ} (w : Fin s → ℝ) (p : Fin s → Fin 3 → ℝ) n
      (h : ∀ j,w j*(p j 0-p j 1)*p j 2^n+w j*(p j 1-p j 2)*p j 0^n+
        w j*(p j 2-p j 0)*p j 1^n=0) : ¬cycle w p n := by
    intro cyc; have ht := add_pos (add_pos (cyc 0) (cyc 1)) (cyc 2)
    dsimp only [E] at ht; rw [←sum_add_distrib,←sum_add_distrib] at ht
    have eq := sum_eq_zero (s:=univ) fun j _ => h j
    exact ht.ne' eq
  constructor
  · intro s w p; exact ⟨nz w p 0 (fun _ => by ring),nz w p 1 (fun _ => by ring)⟩
  constructor
  · intro w p pos l m h lm mh a b i
    have x := a i; have y := b i
    dsimp only [E] at x y ⊢; rw [Fin.sum_univ_two] at x y ⊢
    exact middlePositive _ _ _ _ (pos 0 _) (pos 1 _) lm mh x y
  · let w : Fin 3 → ℝ := ![6/20,13/20,1/20]
    let p : Fin 3 → Fin 3 → ℝ := ![![2/9,4/9,3/9],![7/9,1/9,1/9],![2/9,1/9,6/9]]
    refine ⟨w,p,?_,?_,?_,?_,?_⟩
    · intro j; fin_cases j <;> constructor <;> norm_num [w]
      all_goals constructor
      all_goals first | (intro i; fin_cases i <;> norm_num [p]) | norm_num [Fin.sum_univ_three,p]
    · norm_num [Fin.sum_univ_three,w]
    · intro i; fin_cases i <;> norm_num [E,Fin.sum_univ_three,w,p,Fin.reduceFinMk]
    · norm_num [E,Fin.sum_univ_three,w,p,Fin.reduceFinMk]
    · intro i; fin_cases i <;> norm_num [E,Fin.sum_univ_three,w,p,Fin.reduceFinMk]

end MathlibExt.Probability
