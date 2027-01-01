/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Inverting returns at the boundary of a nearest-neighbor walk -/

@[expose] public section
namespace ReturnLayer
open Finset

/-- **Count weighted returns without crossing below the starting level.**
A zero-length walk has weight one. A return either starts by staying at its base,
or starts with an up-step, makes an excursion above that base, takes its matching
down-step, and continues at the base. The weight $b_h$ is the product of the two
oppositely directed edge weights between levels $h$ and $h+1$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random steps. The
weighted excursion readout is local. Defined here. -/
def moments (a b : Nat → ℚ) (h : Nat) : Nat → ℚ
  | 0 => 1
  | t+1 => a h*moments a b h t+b h*∑ j : Fin t,
      moments a b (h+1) j*moments a b h (t-1-j)
termination_by t => t
decreasing_by all_goals omega

private theorem step a b h t : moments a b h (t+1)=a h*moments a b h t+
    b h*∑ j ∈ range t,moments a b (h+1) j*moments a b h (t-1-j) := by
  rw [moments]; congr 1; congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => moments a b (h+1) j*moments a b h (t-1-j)) t

/-- **Boundary return measurements identify every reachable holding weight and edge product.**
For each level reached through nonzero edge products, both its holding weight and
its next up-down product are identified. This includes the first vanishing edge
product itself, and no parameter strictly beyond that edge. The data are return
weights at every length from the one boundary, not measurements at every level.
Only products of opposite directed weights are observed. The result is algebraic
and does not require normalized transition probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random paths. The
visibility cutoff for return moments is local. Proved here. -/
theorem visible (a b A B : Nat → ℚ) :
    (∀ t,moments a b 0 t=moments A B 0 t) ↔
      ∀ h,(∀ j < h,b j≠0) → a h=A h ∧ b h=B h := by
  let M := moments a b; let N := moments A B
  have strip h (read : ∀ t,M h t=N h t) : a h=A h ∧ b h=B h ∧
      (b h≠0 → ∀ t,M (h+1) t=N (h+1) t) := by
    have h1 := read 1; have h2 := read 2
    have same : a h=A h := by simpa [M,N,moments] using h1
    have edge : b h=B h := by simpa [M,N,moments,same,sum_range_succ] using h2
    refine ⟨same,edge,?_⟩; intro nz t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      have e := read (t+1+1)
      dsimp only [M,N] at e; rw [step a b h (t+1),step A B h (t+1)] at e
      change a h*M h (t+1)+b h*(∑ j ∈ range (t+1),M (h+1) j*M h (t-j))=
        A h*N h (t+1)+B h*(∑ j ∈ range (t+1),N (h+1) j*N h (t-j)) at e
      have before : (∑ j ∈ range t,M (h+1) j*M h (t-j))=∑ j ∈ range t,N (h+1) j*N h (t-j) := by
        apply sum_congr rfl; intro j m; rw [ih _ (mem_range.mp m),read]
      rw [same,←edge,read,sum_range_succ,sum_range_succ,before] at e
      simp only [Nat.sub_self,show M h 0=1 by simp [M,moments],show N h 0=1 by simp [N,moments],
        mul_one,add_right_inj] at e
      exact add_left_cancel (mul_left_cancel₀ nz e)
  constructor
  · intro read h reach; have forward k (ok : ∀ j < k,b j≠0) : ∀ t,M k t=N k t := by
      induction k with
      | zero => exact read
      | succ k ih => exact (strip k (ih (fun j lt => ok j (by omega)))).2.2 (ok k (by omega))
    exact ⟨(strip h (forward h reach)).1,(strip h (forward h reach)).2.1⟩
  · intro visible
    have walk t h (reach : ∀ j < h,b j≠0) : M h t=N h t := by
      induction t using Nat.strong_induction_on generalizing h with
      | ind t ih => cases t with
        | zero => simp [M,N,moments]
        | succ t =>
          obtain ⟨same,edge⟩ := visible h reach
          dsimp only [M,N]; rw [step a b h t,step A B h t]
          change a h*M h t+b h*(∑ j ∈ range t,M (h+1) j*M h (t-1-j))=
            A h*N h t+B h*(∑ j ∈ range t,N (h+1) j*N h (t-1-j))
          rw [same,←edge,ih t (by omega) h reach]; by_cases z : b h=0; · simp [z]
          congr 1; congr 1; apply sum_congr rfl; intro j m; have small := mem_range.mp m
          have next i (lt : i < h+1) : b i≠0 := by
            by_cases eq : i=h; · simpa [eq] using z
            exact reach i (by omega)
          rw [ih j (by omega) _ next,ih _ (by omega) _ reach]
    exact fun t => walk t 0 (by simp)

end ReturnLayer
