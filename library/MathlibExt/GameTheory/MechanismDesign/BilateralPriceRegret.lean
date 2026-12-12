/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # A minimax quote for trading opportunities -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BilateralPriceRegret
open Finset

/-- **Gain lost on a bilateral transaction at a fixed quote.** Seller $i$ accepts any
price at least $a_i$, buyer $i$ accepts any price at most $b_i$, and both accept equality.
With $a_i≤b_i$ the forgone gain is zero on the closed interval and $b_i-a_i$ elsewhere.
One common deterministic price must be set for all the transactions before the choice of
which transaction is to be served. There is no price grid or distribution over quotes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, measures aggregate
value. The loss from an unserved trading opportunity is defined here. -/
def lost (a b p : ℝ) := if a ≤ p ∧ p ≤ b then 0 else b - a

/-- **Worst lost gain is certified by two disjoint price intervals.** For a nonempty
finite book of transactions take the largest, over strictly disjoint pairs of acceptable
price intervals, of the smaller of their two gains. Use zero if there is no such pair.
Call the result $R$. It is the least possible worst lost gain. More generally a quote
has worst loss at most $t≥0$ exactly when it belongs to every acceptable interval of
gain strictly greater than $t$. Those intersections are nonempty precisely from $R$
upwards. Thus all optimal prices are identified even when intervals meet at one point,
and a positive optimum comes with two incompatible transactions witnessing its value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The deterministic quote, disjoint-pair certificate and optimal set are proved here. -/
theorem quote {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ) (trade : ∀ i, a i ≤ b i) :
    let w := fun i => b i - a i
    let worst := fun p => univ.sup' univ_nonempty (fun i => lost (a i) (b i) p)
    let cert := fun z : I × I => if b z.1 < a z.2 then min (w z.1) (w z.2) else 0
    let R := univ.sup' univ_nonempty cert
    (∀ p t, 0 ≤ t → (worst p ≤ t ↔ ∀ i, t < w i → p ∈ Set.Icc (a i) (b i))) ∧
      IsLeast {z | ∃ p, worst p=z} R ∧
      (∀ t, (∃ p, worst p ≤ t) ↔ R ≤ t) ∧
      (0 < R → ∃ i j, b i < a j ∧ min (w i) (w j)=R) := by
  classical
  intro w worst cert R
  have non i : 0 ≤ w i := sub_nonneg.mpr (trade i)
  have hit z : cert z ≤ R := le_sup' cert (mem_univ z)
  let one : I := Classical.choice inferInstance
  have nr : 0 ≤ R := le_trans (by simp [cert, not_lt_of_ge (trade one)]) (hit (one, one))
  have bound p t (nt : 0 ≤ t) : worst p ≤ t ↔ ∀ i, t < w i → p ∈ Set.Icc (a i) (b i) := by
    dsimp [worst]; rw [sup'_le_iff]; simp only [mem_univ, true_implies]
    constructor
    · intro h i big; by_contra out; apply big.not_ge
      simpa [lost, w, show ¬(a i ≤ p ∧ p ≤ b i) from out] using h i
    · intro h i; by_cases ok : p ∈ Set.Icc (a i) (b i)
      · exact (show lost (a i) (b i) p=0 by simp [lost, ok.1, ok.2]) ▸ nt
      · have l : w i ≤ t := le_of_not_gt (fun g => ok (h i g))
        simpa [lost, w, show ¬(a i ≤ p ∧ p ≤ b i) from ok] using l
  have lower p : R ≤ worst p := by
    have z p i : 0 ≤ lost (a i) (b i) p := by dsimp [lost]; split_ifs <;> grind [trade i]
    have n := (z p one).trans (le_sup' (fun i => lost (a i) (b i) p) (mem_univ one))
    dsimp [R]; apply sup'_le; intro ij _; dsimp [cert]; split_ifs with dis
    · by_contra! no; obtain ⟨hu, hv⟩ := lt_min_iff.mp no
      have point := (bound p (worst p) n).1 le_rfl
      exact dis.not_ge ((point ij.2 hv).1.trans (point ij.1 hu).2)
    · exact n
  let S := univ.filter (fun i => R < w i)
  have exist : ∃ p, worst p=R := by
    by_cases yes : S.Nonempty
    · let p := S.sup' yes a
      refine ⟨p, le_antisymm ((bound p R nr).2 ?_) (lower p)⟩; intro i big
      refine ⟨le_sup' a (mem_filter.mpr ⟨mem_univ i, big⟩), ?_⟩
      apply sup'_le; intro j hj; by_contra! bad
      have cap := hit (i, j); dsimp [cert] at cap; rw [ite_eq_left bad] at cap
      exact (lt_min big (mem_filter.mp hj).2).not_ge cap
    · refine ⟨0, le_antisymm ((bound 0 R nr).2 ?_) (lower 0)⟩
      intro i big; exact False.elim (yes ⟨i, mem_filter.mpr ⟨mem_univ i, big⟩⟩)
  obtain ⟨p, ep⟩ := exist
  refine ⟨bound,⟨⟨p, ep⟩, by rintro _ ⟨x, rfl⟩; exact lower x⟩,
    fun t => ⟨fun ⟨x, h⟩ => (lower x).trans h, fun h => ⟨p, ep.trans_le h⟩⟩, ?_⟩
  intro pos; obtain ⟨ij, _, hi⟩ := exists_mem_eq_sup' univ_nonempty cert
  change R=cert ij at hi; dsimp [cert] at hi; split_ifs at hi with dis
  · exact ⟨_, _, dis, hi.symm⟩
  · linarith

end MathlibExt.GameTheory.BilateralPriceRegret
