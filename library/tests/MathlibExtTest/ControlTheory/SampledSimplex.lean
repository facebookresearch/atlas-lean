/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.SampledSimplex
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ControlTheory Filter Set

-- A scalar plant. Under the primary controller the state moves right at an unknown speed in
-- `[0, 1]`, the disturbance; under the backup controller it holds. Decisions come every time
-- unit with an exact estimate, while the monitor allows an estimation error `ε = 1 / 4`; the
-- latency bound is `1 / 2`, the lookahead `δ = 3 / 2`, and `R = Safe = (-∞, 5]`. The monitor
-- keeps the primary controller at `t k = k` for `k ≤ 3`, where `Q k ⊆ R`. At `t 4 = 4` it decides
-- a switch, which takes effect at `9 / 2`, half a time unit later. The closed loop that moves at
-- unit speed until `9 / 2` and holds from then on meets every hypothesis.
example : ∀ s ≥ ((0 : ℕ) : ℝ), min s (9 / 2) ∈ Iic (5 : ℝ) := by
  refine sampled_simplex_safety (X := ℝ)
    (fun a b y ↦ ∀ s ∈ Icc a b, y a ≤ y s ∧ y s ≤ y a + (s - a))
    (fun a b y ↦ ∀ s ∈ Icc a b, y s = y a) (fun s ↦ min s (9 / 2)) (Ici (9 / 2))
    (fun k ↦ (k : ℝ)) ?hprimary ?hbackup (Iic 5) (Iic 5) le_rfl ?hinv
    (fun k ↦ min (k : ℝ) (9 / 2))
    (fun k ↦ Icc (min (k : ℝ) (9 / 2) - 1 / 4) (min (k : ℝ) (9 / 2) + 1 / 4 + 3 / 2))
    (1 / 4) (3 / 2) ?hest ?hsound Nat.strictMono_cast tendsto_natCast_atTop_atTop 1 (1 / 2)
    ?hgap (fun k ↦ k ≤ 3) ?hlat (by norm_num) (by norm_num) ?hkeep ?hlatch
    (Or.inl (Nat.zero_le 3))
  case hprimary =>
    intro a b _ _ _ s hs
    show min a (9 / 2) ≤ min s (9 / 2) ∧ min s (9 / 2) ≤ min a (9 / 2) + (s - a)
    refine ⟨min_le_min hs.1 le_rfl, ?_⟩
    rcases min_cases a (9 / 2 : ℝ) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases min_cases s (9 / 2 : ℝ) with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith [hs.1]
  case hbackup =>
    intro a b _ hab hB s hs
    show min s (9 / 2) = min a (9 / 2)
    rcases hab.eq_or_lt with rfl | hab
    · rw [le_antisymm hs.2 hs.1]
    · -- Some time in `(a, b)` before `9 / 2` would not be a backup time.
      have ha : (9 / 2 : ℝ) ≤ a := by
        by_contra ha
        have hu := mem_Ici.mp (@hB (min ((a + b) / 2) ((a + 9 / 2) / 2))
          ⟨lt_min (by linarith) (by linarith [not_le.mp ha]),
            (min_le_left _ _).trans_lt (by linarith)⟩)
        linarith [min_le_right ((a + b) / 2) ((a + 9 / 2) / 2), not_le.mp ha]
      rw [min_eq_right (ha.trans hs.1), min_eq_right ha]
  case hinv =>
    intro a y hy hya s hs
    have h : y s = y a := hy s hs s ⟨hs, le_rfl⟩
    rw [h]
    exact hya
  case hest =>
    intro k
    show dist (min (k : ℝ) (9 / 2)) (min (k : ℝ) (9 / 2)) ≤ 1 / 4
    rw [dist_self]
    norm_num
  case hsound =>
    intro k τ hτ y hy hyk
    have hy' : ∀ s ∈ Icc (k : ℝ) (k + τ), y k ≤ y s ∧ y s ≤ y k + (s - k) := hy
    have h := hy' (k + τ) ⟨by linarith [hτ.1], le_rfl⟩
    have hyk' : dist (y k) (min (k : ℝ) (9 / 2)) ≤ 1 / 4 := hyk
    rw [Real.dist_eq, abs_le] at hyk'
    exact ⟨by linarith [h.1, hyk'.1], by linarith [h.2, hyk'.2, hτ.2]⟩
  case hgap =>
    intro k
    show ((k + 1 : ℕ) : ℝ) - k ≤ 1
    rw [Nat.cast_succ]
    linarith
  case hlat =>
    intro k hk
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
    exact ⟨max (k : ℝ) (9 / 2), ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩,
      le_max_right _ _⟩
  case hkeep =>
    intro k hk z hz
    have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast (hk : k ≤ 3)
    exact mem_Iic.mpr (by linarith [hz.2, min_le_left (k : ℝ) (9 / 2)])
  case hlatch =>
    intro a ha _
    exact Ici_subset_Ici.mpr ha

-- The backup controller is already in effect at `t 0 = 0` with the state in `R = Safe = {0}`.
-- The primary closed loop is unconstrained, so the lookahead sets are the whole line and the
-- monitor never keeps the primary controller; the backup alone keeps the state at `0`.
example : ∀ s ≥ ((0 : ℕ) : ℝ), (fun _ ↦ (0 : ℝ)) s ∈ ({0} : Set ℝ) := by
  refine sampled_simplex_safety (X := ℝ) (fun _ _ _ ↦ True)
    (fun a b y ↦ ∀ s ∈ Icc a b, y s = y a) (fun _ ↦ 0) (Ici 0) (fun k ↦ (k : ℝ))
    (fun _ _ _ _ _ ↦ trivial) ?hbackup {0} {0} le_rfl ?hinv (fun _ ↦ 0) (fun _ ↦ univ) 0 (3 / 2)
    ?hest (fun _ _ _ _ _ _ ↦ mem_univ _) Nat.strictMono_cast tendsto_natCast_atTop_atTop 1
    (1 / 2) ?hgap (fun _ ↦ False) ?hlat (by norm_num) (by norm_num) (fun _ h ↦ h.elim)
    (fun _ h _ ↦ Ici_subset_Ici.mpr h) (Or.inr ⟨mem_Ici.mpr (Nat.cast_nonneg 0), mem_singleton _⟩)
  case hbackup =>
    intro _ _ _ _ _ _ _
    rfl
  case hinv =>
    intro a y hy hya s hs
    have h : y s = y a := hy s hs s ⟨hs, le_rfl⟩
    rw [h]
    exact hya
  case hest =>
    intro k
    show dist (0 : ℝ) 0 ≤ 0
    rw [dist_self]
  case hgap =>
    intro k
    show ((k + 1 : ℕ) : ℝ) - k ≤ 1
    rw [Nat.cast_succ]
    linarith
  case hlat =>
    intro k _
    exact ⟨k, ⟨le_rfl, by linarith⟩, mem_Ici.mpr (Nat.cast_nonneg k)⟩

-- The hypothesis `0 ≤ ℓmax` cannot be dropped, even for a continuous closed loop. Below is the
-- statement without it, for states in `ℝ`, and a witness against it. The primary controller is
-- `ẋ = d` with `|d| ≤ 1` (its trajectories are the 1-Lipschitz functions) and the backup
-- controller is `ẋ = 0`. Decisions come at `t k = k` with `hmax = 1`, `ℓmax = -1` and
-- `δ = ε = 0`, so no switch can take effect and none is decided, while the lookahead covers
-- only the decision times. With `x t = t`, `Q k = {k}` and `R = Safe = (-∞, 0] ∪ [1, ∞)`, every
-- hypothesis holds but `x (1 / 2) ∉ Safe`.
example : ¬ (∀ (primary backup : ℝ → ℝ → (ℝ → ℝ) → Prop) (x : ℝ → ℝ) (B : Set ℝ) (t : ℕ → ℝ),
    (∀ a b, t 0 ≤ a → a ≤ b → Ioo a b ⊆ Bᶜ → primary a b x) →
    (∀ a b, t 0 ≤ a → a ≤ b → Ioo a b ⊆ B → backup a b x) →
    ∀ (Safe R : Set ℝ), R ⊆ Safe →
    (∀ a (y : ℝ → ℝ), (∀ b ≥ a, backup a b y) → y a ∈ R → ∀ s ≥ a, y s ∈ R) →
    ∀ (xhat : ℕ → ℝ) (Q : ℕ → Set ℝ) (ε δ : ℝ), (∀ k, dist (x (t k)) (xhat k) ≤ ε) →
    (∀ k, ∀ τ ∈ Icc 0 δ, ∀ y : ℝ → ℝ, primary (t k) (t k + τ) y →
      dist (y (t k)) (xhat k) ≤ ε → y (t k + τ) ∈ Q k) →
    StrictMono t → Tendsto t atTop atTop → ∀ (hmax ℓmax : ℝ),
    (∀ k, t (k + 1) - t k ≤ hmax) → ∀ (keep : ℕ → Prop),
    (∀ k, ¬ keep k → ∃ σ ∈ Icc (t k) (t k + ℓmax), σ ∈ B) →
    hmax + ℓmax ≤ δ → (∀ k, keep k → Q k ⊆ R) →
    (∀ a ∈ B, t 0 ≤ a → Ici a ⊆ B) → (keep 0 ∨ (t 0 ∈ B ∧ x (t 0) ∈ R)) →
    ∀ s ≥ t 0, x s ∈ Safe) := by
  intro h
  have hx := h (fun a b y ↦ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |y u - y v| ≤ |u - v|)
    (fun a b y ↦ ∀ u ∈ Icc a b, y u = y a) id ∅ (fun k ↦ (k : ℝ))
    (fun _ _ _ _ _ _ _ _ _ ↦ le_rfl) ?hbackup {s | s ≤ 0 ∨ 1 ≤ s} {s | s ≤ 0 ∨ 1 ≤ s} le_rfl
    ?hinv (fun k ↦ (k : ℝ)) (fun k ↦ {(k : ℝ)}) 0 0 ?hest ?hsound Nat.strictMono_cast
    tendsto_natCast_atTop_atTop 1 (-1) ?hgap (fun _ ↦ True) (fun _ hk ↦ absurd trivial hk)
    (by norm_num) ?hkeep (fun a ha ↦ absurd ha (notMem_empty a)) (Or.inl trivial)
    (1 / 2) (by norm_num)
  · have h' : (1 / 2 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 2 : ℝ) := hx
    norm_num at h'
  case hbackup =>
    intro a b _ hab hB u hu
    rcases hab.eq_or_lt with rfl | hab
    · rw [le_antisymm hu.2 hu.1]
    · exact absurd (hB ⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ (∅ : Set ℝ)) (notMem_empty _)
  case hinv =>
    intro a y hy hya s hs
    rw [hy s hs s ⟨hs, le_rfl⟩]
    exact hya
  case hest =>
    intro k
    show dist (k : ℝ) k ≤ 0
    rw [dist_self]
  case hsound =>
    intro k τ hτ y _ hyk
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    rw [add_zero, mem_singleton_iff]
    rw [Real.dist_eq] at hyk
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hyk)
  case hgap =>
    intro k
    show ((k + 1 : ℕ) : ℝ) - k ≤ 1
    rw [Nat.cast_succ]
    linarith
  case hkeep =>
    intro k _ z hz
    rw [mem_singleton_iff] at hz
    subst hz
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inl (by simp)
    · exact Or.inr (by exact_mod_cast hk)
