/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

private def bit (b : Bool) : ℝ := if b then 1 else 0

private lemma row {w : ℕ} (S : Finset (Fin w)) (b : Bool) :
    (∑ x : Fin w → Bool,(1/2:ℝ)^w *
        (1-∏ j,bit (if j∈S then b else x j))) =
      1-(if b then 1 else if S=∅ then 1 else 0)*(1/2:ℝ)^(w-S.card) := by
  classical
  have card : Fintype.card (Fin w → Bool) = 2^w := by simp
  have norm : (∑ _ : Fin w → Bool,(1/2:ℝ)^w)=1 := by simp [card]
  have comp (x : Fin w → Bool) : (1/2:ℝ)^w*(∏ j,bit (if j∈S then b else x j))=
      ∏ j,(1/2:ℝ)*bit (if j∈S then b else x j) := by rw [prod_mul_distrib]; simp
  simp_rw [mul_sub,mul_one,sum_sub_distrib,norm,comp]
  congr 1
  rw [← Fintype.prod_sum (fun j (v : Bool) => (1/2:ℝ)*bit (if j∈S then b else v))]
  have bw j : (∑ v : Bool,(1/2:ℝ)*bit (if j∈S then b else v)) =
      if j∈S then bit b else 1/2 := by by_cases h : j∈S <;> simp [h,bit]
  simp_rw [bw]; rw [prod_ite]; simp only [filter_mem_eq_inter,univ_inter,prod_const]
  have cmp : univ.filter (fun j : Fin w => j∉S)=Sᶜ := by ext; simp
  rw [cmp,card_compl]; simp only [Fintype.card_fin]; cases b <;> by_cases e : S=∅ <;> simp [bit,e]

/-- **The number of tribes touched controls the exact downward gain of a coalition.**
Partition independent fair bits into $n$ rows of width $w$ and accept if some row is all
true. A coalition occupies $S_i$ in row $i$. Setting its bits true gives acceptance
$1-\prod_i(1-2^{-(w-|S_i|)})$. Setting them false gives acceptance $1-q^{n-t}$, where
$q=1-2^{-w}$ and $t$ counts the rows hit. Thus the gain toward false over the unrestricted
law is $q^{n-t}-q^n$. For every budget $k$, a coalition of at most $k$ bits has gain at most
$q^{n-\min(k,n)}-q^n$, and when $w>0$ some coalition of at most $k$ bits attains this bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition. Fact 4.10, p. 96, gives the acceptance probability $1-(1-2^{-w})^n$
when no coordinate is fixed, which is the case $S_i=\emptyset$ of the first two formulas. The
formulas with fixed coordinates extend it tribe by tribe. Exercise 9.25(d,g), pp. 274–275, defines
coalitional influence toward a value and asks for asymptotic bounds on it for tribes; the book's
notes to Chapter 9, p. 281, attribute the content of Exercise 9.25 to M. Ben-Or and N. Linial,
*Collective coin flipping, robust voting schemes and minima of Banzhaf values*, FOCS 1985, and
*Collective coin flipping*, 1990 (not read; unverified). The statements here are exact for all
$n$ and $w$; no asymptotic choice of the balanced tribes parameters is assumed. -/
theorem tribes_coalition_gains {n w : ℕ} (S : Fin n → Finset (Fin w)) :
    let t := (univ.filter (fun i => (S i).Nonempty)).card
    let q := 1-(1/2:ℝ)^w
    let F := fun (T : Fin n → Finset (Fin w)) (b : Bool) => 1 -
      ∑ x : Fin n → Fin w → Bool, ∏ i,(1/2:ℝ)^w *
        (1-∏ j,(if (if j∈T i then b else x i j) then (1:ℝ) else 0))
    F S true = 1-∏ i,(1-(1/2:ℝ)^(w-(S i).card)) ∧ F S false = 1-q^(n-t) ∧
      F (fun _ => ∅) false - F S false = q^(n-t)-q^n ∧
      (∀ k : ℕ, (∑ i,(S i).card) ≤ k → q^(n-t)-q^n ≤ q^(n-min k n)-q^n) ∧
      ∀ k : ℕ, 0 < w → ∃ T : Fin n → Finset (Fin w), (∑ i,(T i).card) ≤ k ∧
        F (fun _ => ∅) false - F T false = q^(n-min k n)-q^n := by
  classical
  intro t q F
  have form T b : F T b = 1-∏ i,(1-(if b then 1 else if T i=∅ then 1 else 0)*
      (1/2:ℝ)^(w-(T i).card)) := by
    dsimp only [F]; congr 1
    let h (i : Fin n) (x : Fin w → Bool) := (1/2:ℝ)^w*(1-∏ j,bit (if j∈T i then b else x j))
    change (∑ x : Fin n → Fin w → Bool,∏ i,h i (x i)) = _
    rw [← Fintype.prod_sum h]
    exact prod_congr rfl fun i _ => row (T i) b
  have down T : F T false = 1-q^((univ.filter (fun i => T i=∅)).card) := by
    rw [form]; congr 1; simp only [Bool.false_eq_true,ite_false]
    have term i : 1-(if T i=∅ then 1 else 0)*(1/2:ℝ)^(w-(T i).card)=
        if T i=∅ then q else 1 := by by_cases h : T i=∅ <;> simp [h,q]
    simp_rw [term,← prod_filter,prod_const]
  have count : (univ.filter (fun i => S i=∅)).card=n-t := by
    have e : univ.filter (fun i => S i=∅)=(univ.filter (fun i => (S i).Nonempty))ᶜ := by ext; simp
    rw [e,card_compl,Fintype.card_fin]
  have ds := down S; rw [count] at ds
  have d0 : F (fun _ => ∅) false = 1-q^n := by simpa using down (fun _ => ∅)
  refine ⟨by simpa using form S true,ds,by rw [ds,d0]; ring,?_⟩
  constructor
  · intro k budget; apply sub_le_sub_right
    have bound : t ≤ ∑ i,(S i).card := by
      dsimp only [t]; rw [card_filter]; apply sum_le_sum; intro i _; split_ifs with h
      · exact h.card_pos
      · exact Nat.zero_le _
    have tn : t≤n := by simpa [t] using card_le_card (filter_subset (fun i => (S i).Nonempty) univ)
    have qp : q ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
      sub_le_self _ (by positivity)⟩
    exact pow_le_pow_of_le_one qp.1 qp.2 (by omega)
  · intro k hw
    obtain ⟨U,_,hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (show min k n ≤ univ.card by simp)
    let T (i : Fin n) : Finset (Fin w) := if i∈U then {⟨0,hw⟩} else ∅
    have ct i : (T i).card=if i∈U then 1 else 0 := by by_cases hi : i∈U <;> simp [T,hi]
    have comp : univ.filter (fun i => T i=∅)=Uᶜ := by ext i; by_cases h : i∈U <;> simp [T,h]
    refine ⟨T,?_,?_⟩
    · simp_rw [ct]; simp [hU]
    · rw [d0,down,comp,card_compl,Fintype.card_fin,hU]; ring


end MathlibExt.Complexity
