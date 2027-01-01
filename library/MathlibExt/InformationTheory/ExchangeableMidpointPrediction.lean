/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **The midpoint of two exchangeable increments is optimally predicted from their sum.**
On a finite type, take real values $v_i$ and nonnegative symmetric weights $w_{ij}=w_{ji}$.
For a rule $T$, its risk is the weighted sum $\sum_{i,j}w_{ij}(v_i-T(v_i+v_j))^2$. The least
risk is $\frac14\sum_{i,j}w_{ij}(v_i-v_j)^2$. Every rule's risk exceeds it by the weighted sum
$\sum_{i,j}w_{ij}(T(v_i+v_j)-(v_i+v_j)/2)^2$, so a rule attains it exactly when
$T(v_i+v_j)=(v_i+v_j)/2$ at every pair with $w_{ij}>0$. When the weights sum to one, they are
the joint law of two exchangeable increments $U,V$; the sums are then expectations, the rule
predicts $U$ from $U+V$, the least risk is $E[(U-V)^2]/4$, and the increments need not be
independent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.33, p. 181, asks how the endpoint at time $2n$ informs the
midpoint of a symmetric walk, using mutual information. The finite exchangeable-block
squared prediction loss and equality criterion here do not assert that information limit.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exchangeable_midpoint_prediction {X : Type*} [Fintype X] (v : X → ℝ)
    (w : X → X → ℝ) (hn : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i) :
    let total := fun i j => v i + v j
    let risk := fun T : ℝ → ℝ => ∑ i, ∑ j, w i j * (v i - T (total i j)) ^ 2
    let V := (∑ i, ∑ j, w i j * (v i - v j) ^ 2) / 4
    IsLeast (Set.range risk) V ∧ ∀ T : ℝ → ℝ,
      risk T = V + (∑ i, ∑ j, w i j * (T (total i j) - total i j / 2) ^ 2) ∧
      (risk T = V ↔ ∀ i j, 0 < w i j → T (total i j) = total i j / 2) := by
  intro total risk V
  let E := fun (T : ℝ → ℝ) i j => w i j * (T (total i j) - total i j / 2)^2
  have non (T : ℝ → ℝ) i j : 0 ≤ E T i j := mul_nonneg (hn i j) (sq_nonneg _)
  have excess (T : ℝ → ℝ) : risk T = V + ∑ i, ∑ j, E T i j := by
    let F := fun i j => w i j * (v i - T (total i j))^2
    have atom i j : F i j + F j i = (w i j * (v i-v j)^2)/2 + 2 * E T i j := by
      dsimp only [F,total,E]; rw [hs j i,add_comm (v j) (v i)]; ring
    have paired : (∑ i, ∑ j, (F i j + F j i)) = 2*risk T := by
      simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => F j i)]
      change _ = 2 * ∑ i, ∑ j, F i j
      ring
    have e : (∑ i, ∑ j, (F i j + F j i)) =
        (∑ i, ∑ j, w i j * (v i-v j)^2)/2 + 2*(∑ i, ∑ j, E T i j) := by
      calc
        _ = ∑ i, ∑ j, ((w i j * (v i-v j)^2)/2 + 2*E T i j) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => atom i j
        _ = _ := by simp only [sum_add_distrib,←sum_div,←mul_sum]
    rw [e] at paired
    dsimp only [V]; linarith only [paired]
  have zero (T : ℝ → ℝ) : risk T = V ↔ ∀ i j, 0 < w i j → T (total i j) = total i j / 2 := by
    rw [excess]; constructor
    · intro e i j pos
      have z : ∑ i, ∑ j, E T i j = 0 := by linarith only [e]
      have rows k : 0 ≤ ∑ l, E T k l := sum_nonneg fun l _ => non T k l
      have r := (sum_eq_zero_iff_of_nonneg (fun k _ => rows k)).mp z i (mem_univ _)
      have c := (sum_eq_zero_iff_of_nonneg (fun l _ => non T i l)).mp r j (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp c).resolve_left pos.ne'))
    · intro h
      have z i j : E T i j = 0 := by
        rcases (hn i j).eq_or_lt with e|e
        · simp [E,←e]
        · simp [E,h i j e]
      simp [z]
  constructor
  · constructor
    · let mid := fun t : ℝ => t / 2
      exact ⟨mid, (zero mid).mpr (fun _ _ _ => rfl)⟩
    · rintro _ ⟨T,rfl⟩
      exact (le_add_of_nonneg_right (sum_nonneg (fun i _ =>
        sum_nonneg (fun j _ => non T i j)))).trans_eq (excess T).symm
  · intro T
    exact ⟨excess T,zero T⟩

end InformationTheory
