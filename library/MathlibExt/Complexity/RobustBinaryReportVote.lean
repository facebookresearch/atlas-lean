/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private def wt {I : Type*} [DecidableEq I] (U S : Finset I) (p : I → ℝ) :=
  ∏ i∈U, if i∈S then p i else 1-p i

private def avg {I : Type*} [DecidableEq I] (U : Finset I) (p : I → ℝ) (f : Finset I → ℝ) :=
  ∑ S∈U.powerset,wt U S p*f S

private lemma wtPos {I : Type*} [DecidableEq I] (U S : Finset I) {p : I → ℝ}
    (h : ∀ i, p i ∈ Icc (0 : ℝ) 1) : 0≤wt U S p := prod_nonneg fun i _ => by
  split_ifs <;> first | exact (h i).1 | exact sub_nonneg.mpr (h i).2

private lemma avg_insert {I : Type*} [DecidableEq I] {U : Finset I} {a : I} (out : a ∉ U)
    (p : I → ℝ) (f : Finset I → ℝ) : avg (insert a U) p f=
      (1-p a)*avg U p f+p a*avg U p (fun S => f (insert a S)) := by
  dsimp only [avg]; rw [sum_powerset_insert out,mul_sum,mul_sum]; congr 1
  · apply sum_congr rfl; intro S hs; have na : a∉S := fun h => out ((mem_powerset.mp hs) h)
    simp [wt,out,na,mul_assoc]
  · apply sum_congr rfl; intro S _; rw [show wt (insert a U) (insert a S) p=p a*wt U S p by
      dsimp only [wt]; rw [prod_insert out]; simp only [mem_insert_self,ite_true]; congr 1
      apply prod_congr rfl; intro j hj; simp [ne_of_mem_of_not_mem hj out]]; ring

private lemma avg_order {I : Type*} [DecidableEq I] (U : Finset I) (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (f : Finset I → ℝ)
    (h : ∀ i S, 0 ≤ (q i - p i) * (f (insert i S) - f S)) : avg U p f≤avg U q f := by
  induction U using Finset.induction generalizing f with
  | empty => simp [avg,wt]
  | @insert a U out ih =>
    rw [avg_insert out,avg_insert out]; let g := fun S => f (insert a S)
    have gmon := ih g (fun i S => by
      dsimp only [g]; rw [Finset.insert_comm]; exact h i (insert a S))
    have extra : 0≤(q a-p a)*(avg U p g-avg U p f) := by
      dsimp only [avg]; rw [←sum_sub_distrib,mul_sum]; apply sum_nonneg; intro S _
      have z := mul_nonneg (wtPos U S hp) (h a S); dsimp only [g]; linarith only [z]
    change _≤(1-q a)*avg U q f+q a*avg U q g
    linarith only [extra,mul_le_mul_of_nonneg_left (ih f h) (sub_nonneg.mpr (hq a).2),
      mul_le_mul_of_nonneg_left gmon (hq a).1]

/-- **A reliability interval is least favorable at the accuracy nearest to chance.**
A fair hidden bit is reported independently through symmetric binary channels. The accuracy
of each channel can be any point in its own closed interval inside $[0,1]$. At the vector
of accuracies nearest to $1/2$, compare the two conditional probabilities of each report
pattern, predicting one on ties. This single rule has its worst error at that vector and
minimizes worst error among randomized rules. Its decision increases with a positive report
from a favorable channel, decreases for an adverse channel, and is unchanged for an
interval containing chance. Endpoints of zero or one are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.23, p. 237, asks about the sharp threshold for majority. The
minimax rule for independently bounded reporter reliabilities is proved here. -/
theorem robust_binary_report_vote {I : Type*} [Fintype I] [DecidableEq I] (l u : I → ℝ)
    (ll : ∀ i, 0 ≤ l i) (le : ∀ i, l i ≤ u i) (uu : ∀ i, u i ≤ 1) :
    let q := fun i => max (l i) (min (1/2) (u i))
    let W := fun (r : I → ℝ) (S : Finset I) => ∏ i,if i∈S then r i else 1-r i
    let inv := fun (r : I → ℝ) i => 1-r i
    let vote := fun S => if W (inv q) S≤W q S then (1:ℝ) else 0
    let risk := fun r (f : Finset I → ℝ) => (∑ S,(W r S*(1-f S)+W (inv r) S*f S))/2
    (∀ i,q i∈Icc (l i) (u i)) ∧ (∀ r,(∀ i,r i∈Icc (l i) (u i)) → risk r vote≤risk q vote) ∧
      (∀ f,(∀ S,f S∈Icc (0:ℝ) 1) → risk q vote≤risk q f) ∧ ∀ i S,
      (1/2≤q i → vote S≤vote (insert i S)) ∧ (q i≤1/2 → vote (insert i S)≤vote S) := by
  classical
  intro q W inv vote risk
  have ok i : q i∈Icc (l i) (u i) := ⟨le_max_left ..,max_le (le i) (min_le_right ..)⟩
  have unit (r : I → ℝ) (h : ∀ i,r i∈Icc (l i) (u i)) i : r i∈Icc (0:ℝ) 1 :=
    ⟨(ll i).trans (h i).1,(h i).2.trans (uu i)⟩
  have negu r (h : ∀ i,r i∈Icc (0:ℝ) 1) i : inv r i∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (h i).2,by dsimp only [inv]; linarith only [(h i).1]⟩
  have dir i S : (1/2≤q i → vote S≤vote (insert i S)) ∧
      (q i≤1/2 → vote (insert i S)≤vote S) := by
    by_cases mem : i∈S; · simp [Finset.insert_eq_of_mem mem]
    let A := fun r => wt (Finset.univ.erase i) S r
    have split0 r : W r S=(1-r i)*A r := by
      dsimp only [W,A,wt]; rw [←mul_prod_erase _ _ (mem_univ i)]; simp [mem]
    have split1 r : W r (insert i S)=r i*A r := by
      dsimp only [W,A,wt]; rw [←mul_prod_erase _ _ (mem_univ i)]
      simp only [mem_insert_self,ite_true]; congr 1
      apply prod_congr rfl; intro j hj; simp [(mem_erase.mp hj).1]
    have a := wtPos (Finset.univ.erase i) S (unit q ok)
    have b := wtPos (Finset.univ.erase i) S (negu q (unit q ok))
    change 0≤A q at a; change 0≤A (inv q) at b
    dsimp only [vote]; rw [split0,split0,split1,split1,show inv q i=1-q i from rfl,sub_sub_cancel]
    constructor
    · intro hi; have pos := mul_nonneg (show 0≤2*q i-1 by linarith) (add_nonneg a b)
      split_ifs <;> norm_num; linarith
    · intro lo; have pos := mul_nonneg (show 0≤1-2*q i by linarith) (add_nonneg a b)
      split_ifs <;> norm_num; linarith
  have sign (r : I → ℝ) (h : ∀ i,r i∈Icc (l i) (u i)) i S
      : 0≤(r i-q i)*(vote (insert i S)-vote S) := by
    rcases lt_trichotomy (q i) (1/2) with below|mid|above
    · have bound : q i=u i := by dsimp only [q] at below ⊢; grind [le i]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (bound ▸ (h i).2))
        (sub_nonpos.mpr ((dir i S).2 below.le))
    · rw [le_antisymm ((dir i S).2 mid.le) ((dir i S).1 mid.ge),sub_self,mul_zero]
    · have bound : q i=l i := by dsimp only [q] at above ⊢; grind [le i]
      exact mul_nonneg (sub_nonneg.mpr (bound ▸ (h i).1)) (sub_nonneg.mpr ((dir i S).1 above.le))
  have eq r f : risk r f=(avg univ r (fun S => 1-f S)+avg univ (inv r) f)/2 := by
    dsimp only [risk,avg,W,wt]; simp [sum_add_distrib]
  refine ⟨ok,?_,?_,dir⟩
  · intro r h; rw [eq,eq]; apply div_le_div_of_nonneg_right _ (by norm_num); apply add_le_add
    · apply avg_order _ _ _ (unit r h) (unit q ok); intro i S; linarith only [sign r h i S]
    · apply avg_order _ _ _ (negu r (unit r h)) (negu q (unit q ok)); intro i S
      dsimp only [inv]; linarith only [sign r h i S]
  · intro f h; apply div_le_div_of_nonneg_right _ (by norm_num); apply sum_le_sum; intro S _
    dsimp only [vote]; split_ifs with l
    · nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (h S).2)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge l)) (h S).1]

end MathlibExt.Probability
