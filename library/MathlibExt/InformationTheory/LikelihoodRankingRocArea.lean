/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset Set

private noncomputable def credit (a b : ℝ) := if b < a then 1 else if a < b then 0 else (1/2:ℝ)

/-- **Likelihood-ratio ranking maximizes finite ROC area, with an exact formula for the optimum.**
Take a positive and a negative observation independently from finite probability laws $p,q$,
with $q$ strictly positive. For a real score $s$, let $A(s)$ be the probability that the
positive observation scores higher plus half the probability of a tie; we call $A(s)$ the ROC
area of $s$ (the theorem does not relate it to an area under a curve). Equivalently, $A(s)$ is
the sum over negatives $j$ of $q_j$ times the $p$-mass scored strictly above $s_j$ plus half
the $p$-mass tied with $s_j$. The maximum of $A$ over all scores is
$V = 1/2 + \tfrac14\sum_{i,j}|p_iq_j-p_jq_i|$ (sum over ordered pairs), with $1/2 \le V \le 1$,
and the likelihood ratio $p/q$ attains it. A score $s$ attains $V$ exactly when every strict
likelihood-ratio comparison $p_j/q_j < p_i/q_i$ gives $s_j < s_i$; equal ratios may be ranked
in either order or tied.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.1, p. 278, defines area under the testing curve, and Theorem 14.11
in §14.4, p. 284, uses likelihood-ratio thresholds. The finite pairwise area formula and the
characterization of every optimal score are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem likelihood_ranking_roc_area {X : Type*} [Fintype X]
    (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) :
    let L := fun i => p i / q i
    let A := fun s : X → ℝ => ∑ i, ∑ j, p i*q j*
      (if s j < s i then 1 else if s i < s j then 0 else 1/2)
    let V := 1/2+(∑ i,∑ j, |p i*q j-p j*q i|)/4
    1/2 ≤ V ∧ V ≤ 1 ∧ A L = V ∧ IsGreatest (Set.range A) V ∧
      (∀ s, A s=V ↔ ∀ i j, L j < L i → s j < s i) ∧
      ∀ s, A s = ∑ j, q j * ((∑ i, if s j < s i then p i else 0) +
        (∑ i, if s j = s i then p i else 0)/2) := by
  classical
  intro L A V
  let w := fun i j => p i*q j
  have rank (i j) : L j < L i ↔ w j i < w i j := div_lt_div_iff₀ (hq j) (hq i)
  let mix := fun (s : X → ℝ) i j => w i j*credit (s i) (s j)+w j i*credit (s j) (s i)
  have symmArea (s) : 2*A s=∑ i,∑ j,mix s i j := by
    simp only [mix,sum_add_distrib];rw [sum_comm (f := fun i j => w j i*credit (s j) (s i))]
    change 2*A s=A s+A s;ring
  have total : (∑ i,∑ j,w i j)=1 := by simp only [w,← mul_sum,qn,mul_one,pn]
  have total' : (∑ i,∑ j,w j i)=1 := by rw [sum_comm];exact total
  have symmBest : 2*V=∑ i,∑ j,max (w i j) (w j i) := by
    have e i j : max (w i j) (w j i) = (w i j+w j i+|w i j-w j i|)/2 := by
      rcases le_total (w i j) (w j i) with h | h
      · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
      · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)];ring
    simp only [e,← sum_div,sum_add_distrib,total,total'];dsimp only [V,w];ring
  have cell (s : X → ℝ) i j : mix s i j ≤ max (w i j) (w j i) ∧
      (mix s i j = max (w i j) (w j i) ↔
        (L j < L i → s j < s i) ∧ (L i < L j → s i < s j)) := by
    rw [rank,rank];dsimp only [mix,credit]
    rcases lt_trichotomy (w i j) (w j i) with h | h | h <;>
      rcases lt_trichotomy (s i) (s j) with t | t | t <;>
      split_ifs <;> grind
  have eq (s : X → ℝ) : A s=V ↔ ∀ i j,L j < L i → s j < s i := by
    have non i j := sub_nonneg.mpr (cell s i j).1
    constructor
    · intro es i j;have all : (∑ i,∑ j, (max (w i j) (w j i) - mix s i j))=0 := by
        simp only [sum_sub_distrib,←symmArea,←symmBest,es,sub_self]
      have row := (sum_eq_zero_iff_of_nonneg
        (fun i _ => sum_nonneg (fun j _ => non i j))).mp all i (mem_univ i)
      have z := (sum_eq_zero_iff_of_nonneg (fun j _ => non i j)).mp row j (mem_univ j)
      exact ((cell s i j).2.mp (sub_eq_zero.mp z).symm).1
    · intro H
      have e i j := (cell s i j).2.mpr ⟨H i j,H j i⟩
      have h := symmArea s; simp only [e,←symmBest] at h;linarith only [h]
  have le (s : X → ℝ) : A s ≤ V := by
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => (cell s i j).1
    linarith only [symmArea s,symmBest,h]
  have EL := (eq L).2 (fun _ _ h => h)
  have lower : 1/2 ≤ V := by
    apply le_add_of_nonneg_right
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _) (by norm_num)
  refine ⟨lower,?_,EL,⟨⟨L,EL⟩,?_⟩,eq,?_⟩
  · have upper i j : max (w i j) (w j i) ≤ w i j+w j i := by
      have h := mul_nonneg (hp i) (hq j).le;have h' := mul_nonneg (hp j) (hq i).le
      exact max_le (by dsimp [w];linarith) (by dsimp [w];linarith)
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => upper i j
    simp only [sum_add_distrib,total,total',←symmBest] at h;linarith only [h]
  · rintro _ ⟨s,rfl⟩;exact le s
  · intro s
    dsimp only [A];rw [sum_comm]
    apply sum_congr rfl;intro j _
    rw [sum_div,mul_add,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    rcases lt_trichotomy (s j) (s i) with h | h | h <;> split_ifs <;> grind

end InformationTheory
