/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What a flexible volume commitment reveals about demand -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FlexibleDemandSpreadReadout
open Finset

/-- **Deviation charge outside a contracted volume band.** Reserve the entire
interval from $a$ to $a+k$ before learning demand $d$. Any delivery inside the
interval is permitted. Each missing or surplus unit beyond the nearer endpoint
costs one, and an endpoint demand incurs no charge.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The volume band and the symmetric deviation charge are defined here. -/
def charge (a k d : ℝ) := max 0 (a - d) + max 0 (d - a - k)

/-- **Optimized band charges identify paired demand spreads rather than demand levels.**
Pair the smallest demand with the largest, the next smallest with the next largest,
and so on in a finite nonempty equally weighted book of even size. Thus the pair
intervals are nested, with nonnegative lower and upper endpoints. For any
nonnegative band width $k$, the least total charge over nonnegative starting
volumes equals the sum of the positive excesses of the paired spreads over $k$.
All minimizing starts lie between the two breakpoints of every pair, and every
nonnegative such start minimizes. If all spreads are integers, one further unit
of width saves exactly the number of spreads exceeding the old integer width.
The entire series therefore fixes their histogram but not the levels: moving
individual pairs together does not change the bill so long as nesting is kept.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the feasible
choice comparison. The volume optimum and spread readout are derived here. -/
theorem readout {I : Type*} [Fintype I] [Nonempty I] (l r : I → ℝ)
    (levels : ∀ i, 0 ≤ l i ∧ l i ≤ r i)
    (nested : ∀ i j, (l i ≤ l j ∧ r j ≤ r i) ∨ (l j ≤ l i ∧ r i ≤ r j)) :
    let cost := fun k a => ∑ i, (charge a k (l i) + charge a k (r i))
    let V := fun k => ∑ i, max 0 (r i - l i - k)
    (∀ k≥0, IsLeast {z | ∃ a≥0, cost k a=z} (V k) ∧ ∀ a≥0,
      (cost k a=V k ↔ ∀ i, a ∈ Set.Icc (min (l i) (r i - k)) (max (l i) (r i - k)))) ∧
      ∀ g : I → ℕ, (∀ i, r i - l i=(g i : ℝ)) → ∀ n : ℕ,
        V n - V (n + 1)=(∑ i, if n<g i then (1 : ℝ) else 0) := by
  classical
  intro cost V
  have pair x y k (xy : x≤y) (kn : 0≤k) a :
      max 0 (y - x - k)≤charge a k x + charge a k y ∧
      (charge a k x + charge a k y=max 0 (y - x - k) ↔
        a ∈ Set.Icc (min x (y - k)) (max x (y - k))) := by
    dsimp only [charge, Set.mem_Icc]; rcases le_total x (y - k) with wide|narrow
    · rw [min_eq_left wide, max_eq_right wide, max_eq_right (show 0≤y - x - k by linarith)]
      have zl := le_max_right (0 : ℝ) (a - x); have zr := le_max_right (0 : ℝ) (y - a - k)
      have z₁ := le_max_left (0 : ℝ) (x - a - k); have z₂ := le_max_left (0 : ℝ) (a - y)
      refine ⟨by linarith only [zl, zr, z₁, z₂], ?_, ?_⟩
      · intro eq; constructor
        · by_contra! no; linarith only [eq, zr, z₁, z₂, le_max_left (0 : ℝ) (a - x), no]
        · by_contra! no; linarith only [eq, zl, z₁, z₂, le_max_left (0 : ℝ) (y - a - k), no]
      · rintro ⟨lo, hi⟩; rw [max_eq_right (sub_nonneg.mpr lo),
          max_eq_left (show x - a - k≤0 by linarith), max_eq_left (show a - y≤0 by linarith),
          max_eq_right (show 0≤y - a - k by linarith)]; ring
    · rw [min_eq_right narrow, max_eq_left narrow, max_eq_left (show y - x - k≤0 by linarith)]
      have e₁ := le_max_left (0 : ℝ) (a - x); have e₂ := le_max_left (0 : ℝ) (x - a - k)
      have e₃ := le_max_left (0 : ℝ) (a - y); have e₄ := le_max_left (0 : ℝ) (y - a - k)
      refine ⟨by linarith only [e₁, e₂, e₃, e₄], ?_, ?_⟩
      · intro eq; exact ⟨by linarith only [eq, e₁, e₂, e₃, le_max_right (0 : ℝ) (y - a - k)],
          by linarith only [eq, e₂, e₃, e₄, le_max_right (0 : ℝ) (a - x)]⟩
      · rintro ⟨lo, hi⟩
        rw [max_eq_left (sub_nonpos.mpr hi), max_eq_left (show x - a - k≤0 by linarith),
          max_eq_left (show a - y≤0 by linarith), max_eq_left (show y - a - k≤0 by linarith)]; ring
  constructor
  · intro k kn; let low := fun i => min (l i) (r i - k); let high := fun i => max (l i) (r i - k)
    have cross i j : low i≤high j := by
      rcases nested i j with ⟨a, _⟩|⟨_, b⟩
      · exact (min_le_left ..).trans (a.trans (le_max_left ..))
      · exact (min_le_right ..).trans ((sub_le_sub_right b _).trans (le_max_right ..))
    obtain ⟨m, _, top⟩ := Finset.exists_max_image univ low univ_nonempty
    let a := max 0 (low m); have af : 0≤a := le_max_left ..
    have all i : a ∈ Set.Icc (low i) (high i) := ⟨(top i (mem_univ _)).trans (le_max_right ..),
      max_le ((levels i).1.trans (le_max_left ..)) (cross m i)⟩
    have eq z : cost k z=V k ↔ ∀ i, z ∈ Set.Icc (low i) (high i) := by
      constructor
      · intro e
        have diff : (∑ i, (charge z k (l i) + charge z k (r i) - max 0 (r i - l i - k)))=0 := by
          rw [sum_sub_distrib]; exact sub_eq_zero.mpr e
        intro i; apply (pair _ _ k (levels i).2 kn z).2.1
        exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
          (fun j _ => sub_nonneg.mpr (pair _ _ _ (levels j).2 kn z).1)).1 diff i (mem_univ _))
      · intro hit; exact sum_congr rfl (fun i _ => (pair _ _ k (levels i).2 kn z).2.2 (hit i))
    refine ⟨⟨⟨a, af, (eq a).2 all⟩, ?_⟩, fun z _ => eq z⟩
    rintro z ⟨b, _, rfl⟩; exact sum_le_sum (fun i _ => (pair _ _ k (levels i).2 kn b).1)
  · intro g hs n; dsimp [V]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [hs]; by_cases lt : n<g i
    · have le : (n : ℝ) + 1≤g i := by exact_mod_cast Nat.succ_le_of_lt lt
      simp only [lt,↓reduceIte, max_eq_right (show 0≤(g i : ℝ) - n by linarith),
        max_eq_right (show 0≤(g i : ℝ) - (n + 1) by linarith)]; ring
    · have le : (g i : ℝ)≤n := by exact_mod_cast le_of_not_gt lt
      simp only [lt,↓reduceIte, max_eq_left (show (g i : ℝ) - n≤0 by linarith),
        max_eq_left (show (g i : ℝ) - (n + 1)≤0 by linarith)]; ring

end MathlibExt.GameTheory.FlexibleDemandSpreadReadout
