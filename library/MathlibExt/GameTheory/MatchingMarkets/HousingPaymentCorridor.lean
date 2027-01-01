/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Sharing housing-exchange gains on a capped settlement path -/

@[expose] public section
namespace MathlibExt.GameTheory.HousingPaymentCorridor
open Finset

/-- **An exchange giving every owner the stated net gain or more.** In a fixed housing
exchange, owner $i$ has intrinsic gain $g_i$ relative to keeping their current home.
They receive cash $x_i$ and send $x_{i+1}$ to the next owner. Every link has its own
nonnegative limit; nothing enters at the start or leaves at the end. Realized gains
can be negative before remittances. Cash cannot flow back up the path.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint gains
with individual alternatives. The fixed exchange and limited payments are defined here. -/
def delivers (n : ℕ) (g C : ℕ → ℝ) (t : ℝ) (x : ℕ → ℝ) :=
  x 0=0 ∧ x n=0 ∧ (∀ i≤n, x i ∈ Set.Icc 0 (C i)) ∧ ∀ i<n, t≤g i + x i - x (i + 1)

/-- **A consecutive group sets the best common gain achievable under local payment limits.**
There is at least one owner, every cap is nonnegative and the two outside caps $C_0$ and $C_n$ are
zero. For each nonempty interval of owners, add its incoming cash limit to the sum of its
intrinsic gains and divide by the number of its members. The least of these bounds is attained by
an actual settlement and equals the largest gain guaranteed to every owner. This tests a fixed
exchange rather than searching for a different circle of participants. In particular, even if
grand total gain is positive, a section whose losses exceed its incoming limit prevents unanimous
consent. No budget is taken from outside the exchange.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns allocations
relative to individual alternatives. The interval price and attaining payments are proved here. -/
theorem floor (n : ℕ) (live : 0 < n) (g C : ℕ → ℝ) (caps : ∀ i, 0 ≤ C i)
    (first : C 0 = 0) (last : C n = 0) :
    let P := fun j => ∑ i ∈ range j, g i
    let rate := fun i j : ℕ => (C i + P j - P i) / ((j : ℝ) - i)
    ∃ i j : ℕ, i<j ∧ j≤n ∧ (∀ a b : ℕ, a<b → b≤n → rate i j≤rate a b) ∧
      IsGreatest {t : ℝ | ∃ x, delivers n g C t x} (rate i j) := by
  intro P rate
  let E := ((range n) ×ˢ (range (n + 1))).filter fun e : ℕ × ℕ => e.1<e.2
  have ij a b (ab : a<b) (bn : b≤n) : (a, b) ∈ E := by
    simp only [E, mem_filter, mem_product, mem_range]; omega
  have ne : E.Nonempty := ⟨(0, 1), ij 0 1 (by decide) live⟩
  obtain ⟨⟨i, j⟩, chosen, least⟩ := E.exists_min_image (fun e => rate e.1 e.2) ne
  have left := (mem_filter.mp chosen).2; have right := (mem_product.mp (mem_filter.mp chosen).1).2
  change i<j at left; have upper : j≤n := by have h := mem_range.mp right; omega
  let t := rate i j; have low a b (lt : a<b) (hi : b≤n) : t≤rate a b := least _ (ij a b lt hi)
  have step k : P (k + 1)=P k + g k := sum_range_succ _ _
  refine ⟨i, j, left, upper, low,⟨?_, ?_⟩⟩
  · let x := fun z => Nat.rec (motive := fun _ => ℝ) 0 (fun k v => min (C (k + 1)) (v + g k - t)) z
    have nx k : x (k + 1)=min (C (k + 1)) (x k + g k - t) := rfl
    have origin z : ∃ a≤z, x z=C a + P z - P a - ((z : ℝ) - a) * t := by
      induction z with
      | zero => exact ⟨0, le_rfl, by dsimp [x]; rw [first]; ring⟩
      | succ z ih =>
        rw [nx]; rcases le_or_gt (C (z + 1)) (x z + g z - t) with c|c
        · exact ⟨_, le_rfl, by rw [min_eq_left c]; ring⟩
        · obtain ⟨a, az, eq⟩ := ih
          exact ⟨a, by omega, by rw [min_eq_right c.le, eq, step, Nat.cast_succ]; ring⟩
    have lb z (zn : z≤n) : 0≤x z := by
      obtain ⟨a, az, eq⟩ := origin z; rcases lt_or_eq_of_le az with lt|hit
      · have pos : (0 : ℝ)<(z : ℝ) - a := sub_pos.mpr (by exact_mod_cast lt)
        have enough := (le_div_iff₀ pos).1 (low a z lt zn); rw [eq]; linarith only [enough]
      · subst a; rw [eq]; linarith only [caps z]
    have ub z : x z≤C z := by
      cases z with
      | zero => rw [first]; exact le_rfl
      | succ z => rw [nx]; exact min_le_left ..
    refine ⟨x, rfl, le_antisymm ((ub n).trans_eq last) (lb n le_rfl),
      fun z zn => ⟨lb z zn, ub z⟩, ?_⟩
    intro z _; rw [nx]; linarith only [min_le_right (C (z + 1)) (x z + g z - t)]
  · rintro s ⟨x, ok⟩
    have cut a b (ab : a≤b) (bn : b≤n) : ((b : ℝ) - a) * s≤x a + P b - P a - x b := by
      induction b with
      | zero =>
        have eq : a=0 := by omega
        subst a; simp
      | succ b ih =>
        rcases lt_or_eq_of_le ab with lt|eq
        · have z := ih (by omega) (by omega); rw [step, Nat.cast_succ]
          linarith only [z, ok.2.2.2 b (by omega)]
        · subst a; simp
    have pos : (0 : ℝ)<(j : ℝ) - i := sub_pos.mpr (by exact_mod_cast left)
    apply (le_div_iff₀ pos).2
    linarith only [cut i j left.le upper, (ok.2.2.1 i (by omega)).2, (ok.2.2.1 j upper).1]

end MathlibExt.GameTheory.HousingPaymentCorridor
