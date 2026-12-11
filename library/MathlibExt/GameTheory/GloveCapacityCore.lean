/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Capacity and the core in a glove market -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GloveCapacityCore

open Finset
variable {I : Type*} [Fintype I]

/-- **Core payments in a glove market with one capacity holder.** There are $k$ left gloves
held by one participant; each member of a finite set of suppliers owns one right glove. A
pair is worth one. The holder receives $g$ and suppliers receive $x_i$. Efficiency allocates
all $\min(k,|I|)$ units. Coalitions without the holder are covered by nonnegative supplier
payments; a holder coalition with suppliers $S$ must receive at least $\min(k,|S|)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, and Exercise 12.1, p. 215, define the core
and ask for Shapley values in the two-left-glove market. This capacity model is defined here. -/
def InCore (k : ℕ) (g : ℝ) (x : I → ℝ) :=
  g + (∑ i, x i) = (min k (Fintype.card I) : ℕ) ∧ (∀ i, 0 ≤ x i) ∧
    ∀ S : Finset I, (min k S.card : ℕ) ≤ g+∑ i ∈ S, x i

/-- **Deletion bound for an approximate core.** In the finite glove market, let payments be
efficient and suppose each coalition containing the holder falls short of its own worth by at
most $ε$. Any group of suppliers whose removal leaves at least $k$ suppliers has aggregate
payment at most $ε$. Only the constraint for that group's complement is needed, and individual
supplier payments do not need to be nonnegative for this bound.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 12.1, p. 215, gives the glove endowments
for capacity two. The coalitional tolerance bound for general capacity is proved here. -/
theorem deletion (k : ℕ) (g ε : ℝ) (x : I → ℝ)
    (eff : g + (∑ i, x i) = (min k (Fintype.card I) : ℕ))
    (coal : ∀ S : Finset I, (min k S.card : ℕ) ≤ g + (∑ i ∈ S, x i) + ε)
    (D : Finset I) (room : k + D.card ≤ Fintype.card I) : (∑ i ∈ D, x i) ≤ ε := by
  classical
  have h := coal (univ \ D); have count : (univ \ D).card = Fintype.card I - D.card := by
    simp [card_sdiff]
  rw [count, min_eq_left (by omega)] at h; rw [min_eq_left (by omega)] at eff
  have sums := sum_sdiff (f := x) (subset_univ D); linarith

/-- **Two capacity regimes for the entire core.** When the finite supplier population exceeds
$k$, every core payment to a supplier is zero and the holder keeps $k$. When there are at
most $k$ suppliers, each can get any payment in the unit interval, independently of the rest,
and the holder gets the remaining worth. This includes empty populations and capacity zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, and Exercise 12.1, p. 215, discuss the core
and the glove model. The full core classification for all integer capacities is proved here. -/
theorem core_regimes (k : ℕ) (g : ℝ) (x : I → ℝ) :
    (k < Fintype.card I → (InCore k g x ↔ g=k ∧ ∀ i, x i=0)) ∧
    (Fintype.card I ≤ k → (InCore k g x ↔
      g=(Fintype.card I : ℝ) - (∑ i, x i) ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)) := by
  classical
  constructor
  · intro hk; constructor
    · rintro ⟨eff, nn, coal⟩
      have zero (i : I) : x i=0 := by
        have le := deletion k g 0 x eff (fun s => by simpa using coal s) {i} (by simp; omega)
        exact le_antisymm (by simpa using le) (nn i)
      exact ⟨by simpa [zero, min_eq_left hk.le] using eff, zero⟩
    · rintro ⟨rfl, z⟩; refine ⟨by simp [z, min_eq_left hk.le], by simp [z], ?_⟩
      intro s; simp [z]
  · intro hk; constructor
    · rintro ⟨eff, nn, coal⟩; rw [min_eq_right hk] at eff
      refine ⟨by linarith, fun i => ⟨nn i, ?_⟩⟩
      have h := coal (univ.erase i); have cnt := card_erase_add_one (mem_univ i)
      rw [card_univ] at cnt; rw [min_eq_right (by omega)] at h
      have count : ((univ.erase i).card : ℝ) + 1 = Fintype.card I := by exact_mod_cast cnt
      have sums := sum_erase_add (s := univ) x (mem_univ i); linarith
    · rintro ⟨rfl, box⟩; refine ⟨by simp [min_eq_right hk], fun i => (box i).1, ?_⟩
      intro S; have sub := subset_univ S; have count := card_le_card sub; rw [card_univ] at count
      rw [min_eq_right (count.trans hk)]
      have le := sum_le_sum (s := univ \ S) (fun i _ => (box i).2)
      have c := card_sdiff_add_card_eq_card sub; rw [card_univ] at c
      have cc : ((univ \ S).card : ℝ) + (S.card : ℝ) = Fintype.card I := by exact_mod_cast c
      simp only [sum_const, nsmul_eq_mul, mul_one] at le
      have sums := sum_sdiff (f := x) sub; linarith

end MathlibExt.GameTheory.GloveCapacityCore
