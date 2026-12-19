/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace BinaryPolynomial

open Finset
open scoped BigOperators

/-- **Full binary degree and truth-table parity.** Index each Boolean input by its support,
so that a squarefree monomial indexed by $S$ is one on $T$ exactly when $S\subseteq T$.
In a multilinear representation over $\mathbb F_2$, the coefficient of the full monomial
is one exactly when the truth table takes the value one on an odd number of inputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.2, Proposition 6.21 and Corollary 6.22, p. 149. -/
theorem top_monomial_iff_odd {n : ℕ} (a : Finset (Fin n) → ZMod 2)
    (f : Finset (Fin n) → Bool) (rep : ∀ T, (if f T then (1 : ZMod 2) else 0) =
      ∑ S ∈ T.powerset, a S) : a univ = 1 ↔ Odd (univ.filter (fun T => f T)).card := by
  classical
  have cnt (S : Finset (Fin n)) : (univ.filter (fun T : Finset (Fin n) => S ⊆ T)).card =
      2 ^ (Sᶜ.card) := by
    rw [← card_powerset]
    apply card_bij (fun T _ => T \ S)
    · intro T _; apply mem_powerset.mpr; intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2
    · intro T hT U hU e
      have eT := sdiff_union_of_subset (mem_filter.mp hT).2
      have eU := sdiff_union_of_subset (mem_filter.mp hU).2
      rw [← eT,← eU,e]
    · intro U hU; refine ⟨U ∪ S, by simp, ?_⟩
      have sub := mem_powerset.mp hU
      ext i; simp only [mem_sdiff,mem_union]; constructor
      · tauto
      · intro hi; exact ⟨Or.inl hi,mem_compl.mp (sub hi)⟩
  have top : (∑ T : Finset (Fin n), if f T then (1 : ZMod 2) else 0) = a univ := by
    simp_rw [rep,show ∀ T : Finset (Fin n), T.powerset = univ.filter (· ⊆ T) by intro; ext; simp,
      sum_filter]; rw [sum_comm,sum_eq_single univ]
    · simp
    · intro S _ ne
      rw [← sum_filter, sum_const,nsmul_eq_mul,cnt,Nat.cast_pow]
      have nz : Sᶜ.card ≠ 0 := by simpa using ne
      simp [show (2 : ZMod 2) = 0 by decide,nz]
    · simp
  rw [← top,← sum_filter,sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_one_iff_odd]

end BinaryPolynomial
