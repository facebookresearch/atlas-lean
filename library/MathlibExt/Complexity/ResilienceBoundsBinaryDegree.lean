/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace BinaryPolynomial

open Finset
open scoped BigOperators

private lemma subcube_top {n} (a : Finset (Fin n) → ZMod 2) (f : Finset (Fin n) → Bool)
    (rep : ∀ T, (if f T then (1 : ZMod 2) else 0) = ∑ U ∈ T.powerset, a U) (S : Finset (Fin n)) :
    a S = ((S.powerset.filter (fun T => f T)).card : ZMod 2) := by
  classical
  rw [natCast_card_filter]; simp_rw [rep]
  have outer : ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, a U =
      ∑ U ∈ S.powerset, ∑ T ∈ Icc U S, a U := by
    calc _ = ∑ T ∈ S.powerset, ∑ U ∈ S.powerset, if U ⊆ T then a U else 0 := by
           apply sum_congr rfl; intro T ht
           rw [← sum_filter,show S.powerset.filter (· ⊆ T) = T.powerset by
             ext U; simp only [mem_filter,mem_powerset]; exact and_iff_right_of_imp
               (fun h => h.trans (mem_powerset.mp ht))]
         _ = _ := by
           rw [sum_comm]; apply sum_congr rfl; intro U _
           rw [← sum_filter,show S.powerset.filter (U ⊆ ·) = Icc U S by ext; simp [and_comm]]
  rw [outer,sum_eq_single S]
  · simp
  · intro U hu ne; rw [sum_const,nsmul_eq_mul,card_Icc_finset (mem_powerset.mp hu),Nat.cast_pow]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,ne⟩)
    simp [show (2 : ZMod 2) = 0 by decide,show S.card-U.card ≠ 0 by omega]
  · simp

/-- **Correlation immunity limits algebraic degree.** Suppose that fixing at most $k$ of $n$
input bits to any values leaves a Boolean function's fraction of true outputs unchanged. If
$k<n$, its multilinear binary polynomial has degree at most $n-k$. If the truth table is also
balanced and $k+1<n$, the degree bound improves to $n-k-1$. A subset denotes the support of
an input; fixed-pattern densities are compared by clearing their denominators.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.2, Proposition 6.24 and Siegenthaler’s theorem, pp. 150–151, using
Proposition 6.21, p. 149. -/
theorem siegenthaler_degree_bounds {n k : ℕ} (f : Finset (Fin n) → Bool)
    (a : Finset (Fin n) → ZMod 2)
    (rep : ∀ T, (if f T then (1 : ZMod 2) else 0) = ∑ U ∈ T.powerset, a U) :
    let ones := (univ.filter fun x => f x).card
    let fixed := fun (J z : Finset (Fin n)) => (univ.filter fun x => x ∩ J = z ∧ f x = true).card
    (∀ J : Finset (Fin n), J.card ≤ k → ∀ z ⊆ J, 2^J.card * fixed J z = ones) →
      ((k < n → ∀ S : Finset (Fin n), n-k < S.card → a S = 0) ∧
      (k+1 < n → 2*ones = 2^n → ∀ S : Finset (Fin n), n-k-1 < S.card → a S = 0)) := by
  classical
  intro ones fixed imm
  let C (S : Finset (Fin n)) := (S.powerset.filter fun x => f x).card
  have eq (S : Finset (Fin n)) (small : n-S.card ≤ k) : 2^(n-S.card) * C S = ones := by
    have size : Sᶜ.card = n - S.card := by simp [card_compl]
    have fix := imm Sᶜ (size ▸ small) ∅ (empty_subset _)
    have h : (univ.filter (fun x : Finset (Fin n) => x ∩ Sᶜ = ∅ ∧ f x = true)) =
        S.powerset.filter (fun x => f x) := by
      ext; simp [← disjoint_iff_inter_eq_empty,disjoint_compl_right_iff]
    simpa only [C,fixed,h,size] using fix
  have even (S : Finset (Fin n)) (c : ℕ) (h : C S = 2*c) : a S = 0 := by
    rw [subcube_top a f rep S]; change (C S : ZMod 2) = 0; simp [h,show (2 : ZMod 2) = 0 by decide]
  constructor
  · intro hk S gt
    have hn := card_le_univ S; rw [Fintype.card_fin] at hn
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have e := eq (S.erase i) (by rw [card_erase_of_mem hi]; omega)
    rw [card_erase_of_mem hi, show n-(S.card-1)=n-S.card+1 by omega,pow_succ, ← eq S (by omega),
      mul_assoc] at e
    exact even S _ (Nat.eq_of_mul_eq_mul_left (by positivity) e.symm)
  · intro hk bal S gt
    have hn := card_le_univ S; rw [Fintype.card_fin] at hn
    have e := eq S (by omega)
    have powers : (2 : ℕ)^(n-S.card) * (2 * (2 * 2^(S.card-2))) = 2^n := by
      rw [← pow_succ', ← pow_succ', ← pow_add]; congr 1; omega
    have h : 2^(n-S.card) * (2 * C S) = 2^(n-S.card) * (2 * (2 * 2^(S.card-2))) := by
      rw [powers, mul_left_comm, e,bal]
    exact even S _ (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_left (by positivity) h))

end BinaryPolynomial
