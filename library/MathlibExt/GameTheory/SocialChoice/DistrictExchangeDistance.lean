/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Repairing district targets without changing the popular vote -/

@[expose] public section
namespace MathlibExt.GameTheory.DistrictExchangeDistance
open Finset

/-- **Number of exchanges for a net change in district tallies.** On a finite roster
of districts, $y_i$ counts the signed change in votes for one party. One exchange moves
one of its voters to a different district and an opposing voter back. For a balanced
change, pair each incoming vote with one outgoing vote. The tally of incoming votes
counts the exchanges; district populations and the aggregate vote stay fixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns aggregating
votes. The exchanges between districts of fixed, not necessarily equal, size are modeled here. -/
def moves {I : Type*} [Fintype I] (y : I → ℤ) := ∑ i, max 0 (y i)

/-- **A feasible district repair costs the larger of the two compulsory flows.**
On any finite roster, possibly empty, give each district an integer interval of allowed
changes from its initial party tally. The intervals encode the desired outcomes and
available voters, and a simultaneous realization preserving the popular vote is given.
Among all such realizations, the smallest exchange count is the larger of the forced
inflow (positive lower bounds) and forced outflow (negative upper bounds in magnitude).
This counts resolved imbalances only once even when several districts need gains and
several others need losses. It does not assert that the original target is feasible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns ballot
aggregation. The minimum number of exchanges for a feasible target is proved here. -/
theorem repair {I : Type*} [Fintype I] (L U w : I → ℤ)
    (known : ∀ i, L i ≤ w i ∧ w i ≤ U i) (balance : (∑ i, w i) = 0) :
    let ok := fun y : I → ℤ => (∑ i, y i)=0 ∧ ∀ i, L i≤y i ∧ y i≤U i
    IsLeast {v : ℤ | ∃ y, ok y ∧ moves y=v} (max (moves L) (moves (fun i => -U i))) := by
  classical
  intro ok; let P := moves L; let Q := moves (fun i => -U i)
  have signed (y : I → ℤ) : moves y - moves (fun i => -y i)=∑ i, y i := by
    dsimp [moves]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; omega
  have lower y (h : ok y) : max P Q≤moves y := by
    have e := signed y; rw [h.1] at e; apply max_le
    · apply sum_le_sum; intro i _; exact max_le_max_left _ (h.2 i).1
    · have z : Q≤moves (fun i => -y i) := by
        apply sum_le_sum; intro i _; exact max_le_max_left _ (neg_le_neg (h.2 i).2)
      omega
  let fit := fun k : ℕ => ∃ y : I → ℤ, ok y ∧ (moves y).toNat=k
  have existsFit : ∃ k, fit k := ⟨_, w,⟨balance, known⟩, rfl⟩
  obtain ⟨y, hy, best⟩ := Nat.find_spec existsFit
  have nn (v : I → ℤ) : 0≤moves v := sum_nonneg (fun _ _ => le_max_left ..)
  have lb := lower y hy
  refine ⟨⟨y, hy, ?_⟩, ?_⟩
  · change moves y=max P Q; by_contra ne
    have big : max P Q<moves y := lt_of_le_of_ne lb (Ne.symm ne)
    have pick (v W : I → ℤ) (g : moves W<moves v) : ∃ i, 0<v i ∧ W i<v i := by
      by_contra! none; apply g.not_ge; apply sum_le_sum; intro i _
      by_cases h : 0<v i
      · exact max_le_max_left _ (none i h)
      · omega
    obtain ⟨i, yi, li⟩ := pick y L ((le_max_left ..).trans_lt big)
    have f := signed y; rw [hy.1] at f
    have out : Q<moves (fun j => -y j) := by linarith only [f, (le_max_right P Q).trans_lt big]
    obtain ⟨j, yj, uj⟩ := pick (fun j => -y j) (fun j => -U j) out
    have ij : i≠j := by rintro rfl; omega
    let z := fun t => y t - (if t=i then 1 else 0) + (if t=j then 1 else 0)
    have feasible : ok z := by
      constructor
      · dsimp [z]; rw [sum_add_distrib, sum_sub_distrib, hy.1]; simp
      · intro t; dsimp [z]; have h := hy.2 t
        by_cases a : t=i
        · subst t; simp [ij]; omega
        · by_cases b : t=j
          · subst t; simp [a]; omega
          · simpa [a, b] using h
    have dec : moves z=moves y - 1 := by
      have pt t : max 0 (z t)=max 0 (y t) - (if t=i then 1 else 0) := by
        dsimp [z]; by_cases a : t=i
        · subst t; simp [ij]; omega
        · by_cases b : t=j
          · subst t; simp [a]; omega
          · simp [a, b]
      dsimp [moves]; rw [sum_congr rfl (fun t _ => pt t), sum_sub_distrib]; simp
    have found : fit (moves z).toNat := ⟨z, feasible, rfl⟩
    have h := Nat.find_min' existsFit found; have y0 := nn y; have z0 := nn z; omega
  · rintro v ⟨y, hy, rfl⟩; exact lower y hy

end MathlibExt.GameTheory.DistrictExchangeDistance
