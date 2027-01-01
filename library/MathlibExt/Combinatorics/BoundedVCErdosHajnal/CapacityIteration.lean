/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.CriticalCapacity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterating restricted subsets at squared scales

On a set critical for a capacity power bound, the joined-block alternative is impossible.
Starting from one fixed-scale restricted subset, maximize the attainable integer scale. Unless
this scale already exceeds the capacity, squaring it produces a contradiction. Beyond the
capacity a greedy homogeneous set gives the contradiction directly.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem small_order {V : Type*} (R : V → V → Bool) (S : Finset V) {d : ℕ}
    (h : S.card < 2) : S.card ≤ capacity R S ^ d := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  · have hp : 0 < capacity R S := Nat.mul_pos (homNumber_pos false hn) (homNumber_pos true hn)
    have pos := Nat.pow_pos hp (n := d)
    omega

/-- Fix `s₀ ≥ 2` and a relative loss exponent `t`. Suppose every subset has an initial
`s₀²`-restricted piece of relative size at least `s₀⁻ᵗ`. Suppose every `s²`-restricted subset,
for `s ≥ s₀`, either refines to an `s⁴`-restricted piece or splits into `s` monochromatically
joined blocks, each of relative size at least `s⁻ᵗ`. The order of every subset is at most its
capacity raised to `s₀t+3`. -/
public theorem capacity_iteration {V : Type*} (R : V → V → Bool) (sym : ∀ x y, R x y = R y x)
    {s₀ t : ℕ} (h₀ : 2 ≤ s₀)
    (start : ∀ S : Finset V, ∃ F ⊆ S, ∃ c, Restricted R c (s₀ ^ 2) F ∧
      S.card ≤ F.card * s₀ ^ t)
    (step : ∀ (F : Finset V) (s : ℕ) (c : Bool), s₀ ≤ s → Restricted R c (s ^ 2) F →
      (∃ U ⊆ F, ∃ c', Restricted R c' (s ^ 4) U ∧ F.card ≤ U.card * s ^ t) ∨
      ∃ L : List (Finset V), L.length = s ∧ L.Pairwise (Joined R c) ∧
        ∀ A ∈ L, A ⊆ F ∧ F.card ≤ A.card * s ^ t) (S : Finset V) :
    S.card ≤ capacity R S ^ (s₀ * t + 3) := by
  classical
  induction S using Finset.strongInductionOn with | _ S below =>
  by_cases hn : 2 ≤ S.card
  swap
  · exact small_order R S (lt_of_not_ge hn)
  let p := capacity R S
  let d := s₀ * t + 3
  have hp : 2 ≤ p := two_le_capacity R sym hn
  by_contra! crit
  let good (s : ℕ) := ∃ F ⊆ S, ∃ c, Restricted R c (s ^ 2) F ∧ S.card ≤ F.card * s ^ t
  let scales := (range (p ^ s₀ + 1)).filter fun s => s₀ ≤ s ∧ good s
  have s₀le : s₀ ≤ p ^ s₀ := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
  have member : s₀ ∈ scales := mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl, start S⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image scales id ⟨_, member⟩
  obtain ⟨hs', hs₀, F, sub, c, hr, large⟩ := mem_filter.mp hs
  have capS : s ≤ p ^ s₀ := Nat.le_of_lt_succ (mem_range.mp hs')
  have s2 := h₀.trans hs₀
  have sp : 0 < s := by omega
  have past : p < s := by
    by_contra! le
    rcases step F s c hs₀ hr with ⟨U, hU, c', hu, wide⟩ | ⟨L, len, pairs, all⟩
    · have square : s ^ 2 ∈ scales := by
        have s_lt_sq : s < s ^ 2 := by nlinarith [Nat.mul_le_mul_right s s2]
        have ub := (Nat.pow_le_pow_left le 2).trans (Nat.pow_le_pow_right (by omega) h₀)
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ub), hs₀.trans s_lt_sq.le,
          U, hU.trans sub, c', by simpa [← pow_mul] using hu, ?_⟩
        calc
          _ ≤ F.card * s ^ t := large
          _ ≤ U.card * s ^ t * s ^ t := Nat.mul_le_mul_right _ wide
          _ = _ := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, pow_two, Nat.mul_assoc]
      have e : s ^ 2 ≤ s := hmax _ square
      nlinarith [Nat.mul_le_mul_right s s2]
    · apply no_wide_join sym below crit (by omega : 0 < p) s2 L len pairs
      intro A hA
      obtain ⟨h₁, h₂⟩ := all A hA
      refine ⟨h₁.trans sub, large.trans ((Nat.mul_le_mul_right (s ^ t) h₂).trans ?_)⟩
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right sp (by
        have e := Nat.mul_le_mul_right t h₀
        omega))
  have enough : 2 * (p + 1) ≤ F.card := by
    by_contra! few
    have cube : 2 * (p + 1) ≤ p ^ 3 := by
      have le := Nat.mul_le_mul_left p hp
      nlinarith [Nat.mul_le_mul_right (p ^ 2) hp]
    apply crit.not_ge
    calc
      _ ≤ F.card * s ^ t := large
      _ ≤ p ^ 3 * (p ^ s₀) ^ t := Nat.mul_le_mul (few.le.trans cube) (Nat.pow_le_pow_left capS t)
      _ = p ^ (s₀ * t + 3) := by rw [pow_add, pow_mul, mul_comm]
  have qlarge : 2 * (p + 1) ≤ s ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul s2 past
  obtain ⟨U, hU, he, hu⟩ := hom_of_restricted sym hr qlarge enough
  have ub : U.card ≤ p := card_le_capacity (hU.trans sub) hu
  omega

end MathlibExt.Combinatorics.PureBlocks
