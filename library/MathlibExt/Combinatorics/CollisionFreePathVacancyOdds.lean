/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Vacancy calibration after rejecting all collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary addresses and collisions, pp. 66–67. Vadhan discusses dictionary addressing.
The conditional path-vacancy measurement and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CollisionFreePathVacancyOdds
open Finset

/-- **Unconditioned mass of a collision-free placement with vacancy at $r$.**
Number the $n+1$ buckets from $0$ to $n$ and take $0≤r≤n$; values outside this range are not
vacancy probabilities. There are $n$ keys, each between buckets $i$ and $i+1$. Independently
send key $i$ left with probability $p_i$. A collision-free vacancy at $r$ forces earlier keys left
and all keys from $r$ onward right, giving this product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary addresses and collisions, pp. 66–67. Vadhan discusses hashed storage and
collisions. This path orientation experiment is defined here. -/
noncomputable def vacancy {n : ℕ} (p : Fin n → ℝ) (r : ℕ) :=
  ∏ i,if i.val < r then p i else 1-p i

/-- **Conditional vacancy probabilities calibrate every independent path choice.**
On a finite path, every vector of strictly positive vacancy masses (up to a common factor)
is realized by one and only one vector of interior choice probabilities. At consecutive
vacancies the two weights differ only in the routing of the intervening key. The recovered
left probability is the later vacancy weight divided by the sum of the two. Normalizing the
recovered placement weights therefore also determines the previously unreported success rate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary addresses and collisions, pp. 66–67. Vadhan describes collisions of key
addresses. The inverse based only on successful vacancy outcomes and the positive-data
realization are proved here. -/
theorem calibrate (n : ℕ) (w : ℕ → ℝ) (positive : ∀ j, j ≤ n → 0 < w j) :
    let p := fun i : Fin n ↦ w (i.val+1)/(w i.val+w (i.val+1))
    let fit := fun q : Fin n → ℝ ↦ ∃ t : ℝ,0 < t ∧ ∀ j,j ≤ n → vacancy q j=t*w j
    (∀ i,p i∈Set.Ioo (0:ℝ) 1) ∧ fit p ∧
      (∀ q,(∀ i,q i∈Set.Ioo (0:ℝ) 1) → (fit q ↔ q=p)) ∧
      (∀ q (i : Fin n),vacancy q (i.val+1)*(1-q i)=vacancy q i.val*q i) := by
  classical
  intro p fit
  have adj (q : Fin n → ℝ) (i : Fin n) :
      vacancy q (i.val+1)*(1-q i)=vacancy q i.val*q i := by
    dsimp [vacancy]; rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j : Fin n ↦
      if j.val < i.val then q j else 1-q j) (mem_univ i)]
    have eq : (∏ j ∈ univ.erase i,if j.val < i.val+1 then q j else 1-q j)=
        ∏ j ∈ univ.erase i,if j.val < i.val then q j else 1-q j := by
      apply prod_congr rfl; intro j hj
      have ne : j.val ≠ i.val := fun e ↦ (mem_erase.mp hj).1 (Fin.ext e)
      by_cases h : j.val < i.val <;> simp [h,show (j.val < i.val+1) ↔ j.val < i.val by omega]
    rw [eq]; simp; ring
  have legal i : p i∈Set.Ioo (0:ℝ) 1 := by
    have l := positive (i : Fin n).val i.isLt.le; have r := positive (i.val+1) i.isLt
    exact ⟨div_pos r (add_pos l r),(div_lt_one (add_pos l r)).mpr (by linarith)⟩
  have prodpos j : 0 < vacancy p j := prod_pos (fun i _ ↦ by split_ifs <;>
    first | exact (legal i).1 | exact sub_pos.mpr (legal i).2)
  have realize : fit p := by
    let t := vacancy p 0/w 0; have nz := (positive 0 (by omega)).ne'
    refine ⟨t,div_pos (prodpos 0) (positive 0 (by omega)),?_⟩; intro j cap
    induction j with
    | zero => dsimp [t]; field_simp
    | succ j ih =>
      let i : Fin n := ⟨j,by omega⟩
      have a := adj p i; change vacancy p (j+1)*(1-p i)=vacancy p j*p i at a
      rw [ih (by omega)] at a; dsimp [p,i] at a
      have l := positive j (by omega); have r := positive (j+1) cap
      field_simp at a; apply mul_right_cancel₀ l.ne'; linear_combination a
  refine ⟨legal,realize,?_,adj⟩
  intro q _; constructor
  · rintro ⟨t,pt,eq⟩; funext i; have a := adj q i
    rw [eq _ i.isLt,eq _ i.isLt.le] at a; dsimp [p]
    apply (eq_div_iff (add_pos (positive _ i.isLt.le) (positive _ i.isLt)).ne').mpr
    apply mul_left_cancel₀ pt.ne'; linear_combination -a
  · rintro rfl; exact realize

end MathlibExt.Combinatorics.CollisionFreePathVacancyOdds
