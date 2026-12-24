/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Quantitative equivalence of two conditional-independence checks on a finite slice.**
For a nonnegative joint mass table at a fixed value of the conditioning variable, write
$s$ for the slice mass, $r_i,c_j$ for its row and column sums, and $D_{ij}=sT_{ij}-r_ic_j$.
The quantity $D_{ij}$ is the sum of the two-by-two minors anchored at $(i,j)$. If all minors
have absolute value at most $e$, each $|D_{ij}|$ is at most the number of cells times $e$.
Conversely, $|D_{ij}|\le e$ everywhere bounds every minor by $4e$. In particular the two
systems of equations have the same zeros, even on a null slice, without dividing by mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.28, p. 180, asks for quadratic equations expressing a discrete
Markov condition. The identity and the two finite error bounds between the residuals are
proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_minor_defect {X Y : Type*} [Fintype X] [Fintype Y]
    (T : X → Y → ℝ) (hn : ∀ i j, 0 ≤ T i j) :
    let r := fun i => ∑ j, T i j
    let c := fun j => ∑ i, T i j
    let s := ∑ i, r i
    let D := fun i j => s * T i j - r i * c j
    let M := fun i j k l => T i j * T k l - T i l * T k j
    (∀ i j, D i j = ∑ k, ∑ l, M i j k l) ∧
      (∀ e : ℝ, (∀ i j k l, |M i j k l| ≤ e) →
        ∀ i j, |D i j| ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * e) ∧
      (∀ e : ℝ, 0 ≤ e → (∀ i j, |D i j| ≤ e) → ∀ i j k l, |M i j k l| ≤ 4*e) ∧
      ((∀ i j, D i j = 0) ↔ ∀ i j k l, M i j k l = 0) := by
  classical
  intro r c s D M
  have rn i : 0 ≤ r i := sum_nonneg fun j _ => hn i j
  have cn j : 0 ≤ c j := sum_nonneg fun i _ => hn i j
  have rt i : r i ≤ s := single_le_sum (fun x _ => rn x) (mem_univ i)
  have total : ∑ j, c j = s := sum_comm
  have ct j : c j ≤ s := (single_le_sum (fun y _ => cn y) (mem_univ j)).trans_eq total
  have tm i j : T i j ≤ s := (single_le_sum (fun y _ => hn i y) (mem_univ j)).trans (rt i)
  have sn : 0 ≤ s := sum_nonneg fun i _ => rn i
  have id i j : D i j = ∑ k, ∑ l, M i j k l := by
    dsimp only [D,M,r,c,s]; simp only [sum_sub_distrib,←mul_sum,←sum_mul]
    ring
  have bound (e : ℝ) (h : ∀ i j k l, |M i j k l| ≤ e) i j :
      |D i j| ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * e := by
    rw [id]; calc
      _ ≤ ∑ k, |∑ l, M i j k l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : X, ∑ _l : Y, e := sum_le_sum fun k _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => h i j k l)
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  have rev (e : ℝ) (he : 0 ≤ e) (h : ∀ i j, |D i j| ≤ e) i j k l : |M i j k l| ≤ 4*e := by
    rcases sn.eq_or_lt with z|pos
    · have zero i j := le_antisymm ((tm i j).trans_eq z.symm) (hn i j)
      simp only [M, zero, mul_zero, sub_self, abs_zero]; positivity
    let A := fun i j => r i*c j
    let B := fun i j => s*T i j
    have ab i j : |A i j| ≤ s*s := by
      rw [abs_of_nonneg (mul_nonneg (rn i) (cn j))]; exact mul_le_mul (rt i) (ct j) (cn j) sn
    have bb i j : |B i j| ≤ s*s := by
      rw [abs_of_nonneg (mul_nonneg sn (hn i j))]; exact mul_le_mul_of_nonneg_left (tm i j) sn
    have prod i j k l : |B i j * B k l - A i j * A k l| ≤ (s*s)*(2*e) := by
      have eq : B i j * B k l - A i j * A k l = D i j * B k l + A i j * D k l := by
        dsimp only [A,B,D]; ring
      rw [eq]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul (D i j) (B k l), abs_mul (A i j) (D k l)]
      have h₁ := mul_le_mul (h i j) (bb k l) (abs_nonneg _) he
      have h₂ := mul_le_mul (ab i j) (h k l) (abs_nonneg _) (mul_nonneg sn sn)
      linarith only [h₁,h₂]
    have eq : (s*s)*M i j k l = (B i j*B k l-A i j*A k l) - (B i l*B k j-A i l*A k j) := by
      dsimp only [M,A,B]; ring
    apply le_of_mul_le_mul_left (a := s*s) _ (mul_pos pos pos)
    rw [← abs_of_nonneg (mul_nonneg sn sn), ←abs_mul, eq]
    refine (abs_sub _ _).trans ?_; have h₁ := prod i j k l; have h₂ := prod i l k j
    rw [abs_of_nonneg (mul_nonneg sn sn)]; linarith only [h₁,h₂]
  refine ⟨id,bound,rev,⟨?_,?_⟩⟩
  · intro hz i j k l
    have h := rev 0 le_rfl (fun i j => by simp [hz]) i j k l
    simpa using h
  · intro hz i j; simp [id,hz]

end InformationTheory
