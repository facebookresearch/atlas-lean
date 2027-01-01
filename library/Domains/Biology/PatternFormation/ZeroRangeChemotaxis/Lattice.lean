/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Defs

import Mathlib.Tactic

/-!
# Finite sectors and hole weights of the zero-range process

Sums over the configurations with at most `Q` particles, the weight `hole` of the configuration that
a particle leaving a site leaves behind, and the nearest-neighbour discrepancy `exch` of these
weights.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory
open scoped ENNReal

/-- Assumptions on a jump rate `g`: `g n ≥ 0`, with equality exactly for `n = 0`;
`|g (n + 1) - g n| ≤ gs`; and `g0 * n ≤ g n` with `g0 > 0`. -/
structure IsRate (g : ℕ → ℝ) (gs g0 : ℝ) : Prop where
  /-- The rate is nonnegative. -/
  nonneg : ∀ n, 0 ≤ g n
  /-- The rate vanishes exactly at `0`. -/
  zero_iff : ∀ n, g n = 0 ↔ n = 0
  /-- Consecutive values of the rate differ by at most `gs`. -/
  lip : ∀ n, |g (n + 1) - g n| ≤ gs
  /-- The slope `g0` is positive. -/
  slope_pos : 0 < g0
  /-- The rate at `n` is at least `g0 * n`. -/
  lin : ∀ n : ℕ, g0 * n ≤ g n

variable {d N : ℕ}

/-- Configurations with at most `Q` particles, as a finite set. -/
noncomputable def sector (d N Q : ℕ) : Finset (Config d N) :=
  (Fintype.piFinset fun _ : Site d N => Finset.range (Q + 1)).filter fun η => ∑ x, η x ≤ Q

/-- Sum of `m η * F η` over the configurations `η` with at most `Q` particles. -/
noncomputable def secAvg (m : Config d N → ℝ) (Q : ℕ) (F : Config d N → ℝ) : ℝ :=
  ∑ η ∈ sector d N Q, m η * F η

/-- Weight `p_x g(ξ_x + 1) m(ξ + δ_x)` of the configuration `ξ` that a particle leaving the site `x`
leaves behind, where `δ_x` is one particle at `x`. -/
noncomputable def hole (g : ℕ → ℝ) (p : Site d N → ℝ) (m : Config d N → ℝ) (x : Site d N)
    (ξ : Config d N) : ℝ :=
  p x * g (ξ x + 1) * m (ξ + Pi.single x 1)

/-- Sum of `|hole x ξ - hole (x + e_i) ξ|` over the sites `x`, the directions `i` and the
configurations `ξ` with at most `Q` particles. -/
noncomputable def exch [NeZero N] (g : ℕ → ℝ) (p : Site d N → ℝ) (m : Config d N → ℝ)
    (Q : ℕ) : ℝ :=
  ∑ x : Site d N, ∑ i : Fin d, ∑ ξ ∈ sector d N Q,
    |hole g p m x ξ - hole g p m (x + Pi.single i 1) ξ|

/-- Rate `p_x g(η_x)` at which a particle leaves the site `x`, without the factor `N²`. -/
noncomputable def flux (g : ℕ → ℝ) (p : Site d N → ℝ) (η : Config d N) (x : Site d N) : ℝ :=
  p x * g (η x)

/-- A configuration lies in `sector d N Q` exactly when it has at most `Q` particles. -/
theorem mem_sector {Q : ℕ} {η : Config d N} : η ∈ sector d N Q ↔ ∑ x, η x ≤ Q := by
  simp only [sector, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h x
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)).trans h)

/-- A rate as in `IsRate` vanishes at `0`. -/
theorem IsRate.zero {g : ℕ → ℝ} {gs g0 : ℝ} (hg : IsRate g gs g0) : g 0 = 0 :=
  (hg.zero_iff 0).2 rfl

/-- A rate as in `IsRate` is positive at every nonzero `n`. -/
theorem IsRate.pos {g : ℕ → ℝ} {gs g0 : ℝ} (hg : IsRate g gs g0) {n : ℕ} (hn : n ≠ 0) :
    0 < g n :=
  lt_of_le_of_ne (hg.nonneg n) fun h => hn ((hg.zero_iff n).1 h.symm)

/-- A rate as in `IsRate` satisfies `g n ≤ gs * n`. -/
theorem IsRate.le_mul {g : ℕ → ℝ} {gs g0 : ℝ} (hg : IsRate g gs g0) (n : ℕ) : g n ≤ gs * n := by
  induction n with
  | zero => simp [hg.zero]
  | succ n ih =>
    have := (abs_le.1 (hg.lip n)).2
    push_cast
    linarith

/-- The increment bound `gs` of a rate as in `IsRate` is positive. -/
theorem IsRate.lip_pos {g : ℕ → ℝ} {gs g0 : ℝ} (hg : IsRate g gs g0) : 0 < gs := by
  have h1 := hg.pos one_ne_zero
  have h2 := hg.le_mul 1
  simp only [Nat.cast_one, mul_one] at h2
  exact h1.trans_le h2

/-- Adding one particle to a configuration raises its number of particles by one. -/
theorem sum_add_single {ξ : Config d N} (x : Site d N) :
    ∑ z, (ξ + Pi.single x 1 : Config d N) z = ∑ z, ξ z + 1 := by
  simp [Finset.sum_add_distrib]

/-- If `g 0 = 0`, removing a particle from `x` turns `flux` into `hole` weights in sector sums. -/
theorem sum_sector_flux {g : ℕ → ℝ} (hg : g 0 = 0) (p : Site d N → ℝ) (m : Config d N → ℝ)
    (x : Site d N) (Q : ℕ) (F : Config d N → ℝ) :
    ∑ η ∈ sector d N (Q + 1), m η * (flux g p η x * F η) =
      ∑ ξ ∈ sector d N Q, hole g p m x ξ * F (ξ + Pi.single x 1) := by
  classical
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (sector d N (Q + 1)) (fun η => η x = 0)]
  have h0 : ∑ η ∈ (sector d N (Q + 1)).filter (fun η => η x = 0),
      m η * (flux g p η x * F η) = 0 := by
    refine Finset.sum_eq_zero fun η hη => ?_
    simp [flux, (Finset.mem_filter.1 hη).2, hg]
  rw [h0, zero_add]
  refine Finset.sum_nbij' (fun ξ => ξ + Pi.single x 1) (fun η => η - Pi.single x 1) ?_ ?_ ?_ ?_ ?_
  · intro ξ hξ
    simp only [Finset.mem_filter, mem_sector, sum_add_single] at hξ ⊢
    refine ⟨by omega, by simp⟩
  · intro η hη
    simp only [Finset.mem_filter, mem_sector] at hη ⊢
    have h : η - Pi.single x 1 + Pi.single x 1 = η := by
      funext z
      by_cases hz : z = x
      · subst hz
        have := hη.2
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hz]
    have h2 := sum_add_single (ξ := η - Pi.single x 1) x
    rw [h] at h2
    omega
  · intro ξ _
    funext z
    simp
  · intro η hη
    simp only [Finset.mem_filter, mem_sector] at hη
    funext z
    by_cases hz : z = x
    · subst hz
      have := hη.2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [Pi.single_eq_of_ne hz]
  · intro ξ _
    simp only [hole, flux, Pi.add_apply, Pi.single_eq_same]
    ring

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
