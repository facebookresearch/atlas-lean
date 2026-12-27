/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MajorityIsLeastStable
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset MathlibExt.Combinatorics.MajorityIsLeastStableAMR127Problem0009Wanted
open scoped BigOperators

/-- **A coordinate of odd majority loses an exact fraction of its influence after two additions.**
With $2m+1$ input signs the flip probability for any chosen bit is
$B_m=\binom{2m}{m}/4^m$: the other inputs must tie. Moving to $2m+3$ bits gives
$B_{m+1}=B_m(2m+1)/(2m+2)$, regardless of which coordinate is marked in each dimension.
Thus the drop is $B_m/(2m+2)>0$ for every $m\ge0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.22(a,b), p. 62, asks for the binomial formula for a majority
influence and strict decrease with odd dimension. The finite ratio and exact relative decrement
for arbitrary coordinates in successive odd dimensions are proved here. No asymptotic estimate
from the later parts is asserted. -/
theorem odd_majority_pivotal_drop (m : ℕ) (i : Fin (2 * m + 1)) (j : Fin (2 * (m + 1) + 1)) :
    let B := fun k : ℕ => (k.centralBinom:ℝ)/4^k
    let I := boolInfluence (majority (2*m+1)) i
    let J := boolInfluence (majority (2*(m+1)+1)) j
    I=B m ∧ J=B (m+1) ∧ J=I*((2*(m:ℝ)+1)/(2*m+2)) ∧ I-J=I/(2*m+2) ∧ J<I := by
  classical
  intro B I J
  let support (k : ℕ) : BoolCube k ≃ Finset (Fin k) :=
    { toFun := fun x => univ.filter fun i => x i
      invFun := fun s i => decide (i∈s)
      left_inv := by intro x; funext i; simp
      right_inv := by intro t; ext i; simp }
  have sumval (k : ℕ) (x : BoolCube k) : (∑ i,cubeVal (x i))=2*((support k x).card:ℝ)-k := by
    have e i : cubeVal (x i)=2*(if x i then (1:ℝ) else 0)-1 := by cases x i <;> norm_num
    simp_rw [e,sum_sub_distrib,←mul_sum,sum_boole]; simp [support]
  have form (k : ℕ) (i : Fin (2*k+1)) : boolInfluence (majority _) i=B k := by
    have sg x : majority (2*k+1) x=1 ∨ majority _ x= -1 := by dsimp [majority]; split_ifs <;> simp
    rw [boolInfluence_eq_expect_ite_ne sg,expect_eq_sum_div_two_pow]
    let e := Fin.insertNthEquiv (fun _ : Fin (2*k+1) => Bool) i
    rw [←e.sum_comp]; simp only [e,Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib,
      Fin.insertNthEquiv_apply,flipCoord,Fin.insertNth_apply_same,Fin.update_insertNth,
      Bool.not_true,Bool.not_false]
    have eval (x : BoolCube (2*k)) b : majority _ (i.insertNth b x)=
        if 0 ≤ cubeVal b+(2*((support _ x).card:ℝ)-2*k) then 1 else -1 := by
      rw [majority,Fin.sum_univ_succAbove _ i]; simp [sumval]
    have pair (x : BoolCube (2*k)) :
        (if majority _ (i.insertNth false x) ≠ majority _ (i.insertNth true x) then (1:ℝ) else 0)+
        (if majority _ (i.insertNth true x) ≠ majority _ (i.insertNth false x) then 1 else 0)=
        2*(if (support _ x).card=k then 1 else 0) := by
      simp_rw [eval]; simp only [cubeVal_true,cubeVal_false]
      rcases lt_trichotomy (support _ x).card k with h|h|h
      · have hk : ((support _ x).card:ℝ)+1 ≤ k := by exact_mod_cast h
        simp [h.ne,show ¬0 ≤ 1+(2*((support _ x).card:ℝ)-2*k) by linarith,
          show ¬0 ≤ -1+(2*((support _ x).card:ℝ)-2*k) by linarith]
      · norm_num [h]
      · have hk : (k:ℝ)+1 ≤ (support _ x).card := by exact_mod_cast h
        simp [h.ne',show 0 ≤ 1+(2*((support _ x).card:ℝ)-2*k) by linarith,
          show 0 ≤ -1+(2*((support _ x).card:ℝ)-2*k) by linarith]
    simp_rw [pair,←mul_sum]; rw [(support _).sum_comp (fun s => if s.card=k then (1:ℝ) else 0)]
    simp [B,sum_boole,←powerset_univ,←powersetCard_eq_filter,Nat.centralBinom,pow_succ,pow_mul]
    ring
  have recurrence : B (m+1)=B m*((2*(m:ℝ)+1)/(2*m+2)) := by
    have h := Nat.succ_mul_centralBinom_succ m
    have e : ((m:ℝ)+1)*((m+1).centralBinom:ℝ)=2*(2*(m:ℝ)+1)*(m.centralBinom:ℝ) := by
      exact_mod_cast h
    dsimp only [B]; rw [pow_succ]; field_simp; linarith only [e]
  have bi : 0 < B m := div_pos (by exact_mod_cast Nat.centralBinom_pos m) (by positivity)
  change _ ∧ _ ∧ _ ∧ _ ∧ _; dsimp only [I,J]; rw [form m i,form (m+1) j,recurrence]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · field_simp; ring
  · exact mul_lt_of_lt_one_right bi ((div_lt_one (by positivity)).mpr (by linarith))

end BooleanCube
