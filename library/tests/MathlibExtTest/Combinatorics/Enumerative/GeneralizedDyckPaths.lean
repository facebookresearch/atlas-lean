/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedDyckPaths
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

/-!
# Tests for generalized Dyck paths

With the Dyck steps $S = \{(1, 1), (1, -1)\}$:

1. the coefficients of $F_S$ at $x^0 y^0$, $x^1 y^1$, $x^2 y^0$ and $x^2 y^2$ are $1$, counting the
   empty path and the paths $(1, 1)$, $(1, 1)(1, -1)$ and $(1, 1)(1, 1)$;
2. the coefficient at $x^2 y^1$ is $0$;
3. the sequence $(1, -1)(1, 1)$ is not a generalized Dyck path, since its first partial sum has
   negative second coordinate.
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedDyckPaths

-- The Dyck steps.
private abbrev D : Finset (ℤ × ℤ) := {(1, 1), (1, -1)}

private theorem mem_D {σ : ℤ × ℤ} : σ ∈ D ↔ σ = (1, 1) ∨ σ = (1, -1) := by
  simp [D]

-- Every Dyck step has positive first coordinate.
private theorem hD : ∀ s ∈ D, 0 < s.1 := by
  simp [D]

-- Every Dyck step has first coordinate `1`, so the first coordinate of the endpoint is the length.
private theorem sum_fst {l : List (ℤ × ℤ)} (h : ∀ σ ∈ l, σ ∈ D) : l.sum.1 = l.length := by
  induction l with
  | nil => simp
  | cons σ t ih =>
    have hσ := mem_D.1 (h σ (List.mem_cons_self ..))
    have ht := ih fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
    rcases hσ with rfl | rfl <;> simp [ht] <;> omega

-- The coefficient at an exponent `e` counts the paths with endpoint `(e 0, e 1)`.
private theorem coeff_apply_eq (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (generalizedDyckEndpointGenFun D hD) =
      ({l | IsGeneralizedDyckPath D l ∧ l.sum = ((e 0 : ℤ), (e 1 : ℤ))}.ncard : ℤ) := by
  rw [MvPowerSeries.coeff_apply, generalizedDyckEndpointGenFun]
  exact_mod_cast (Set.ncard_eq_toFinset_card _ _).symm

-- The coefficient at `x^e₁ y^e₂` counts the paths with endpoint `(e₁, e₂)`.
private theorem coeff_eq (e₁ e₂ : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 e₁ + Finsupp.single 1 e₂)
        (generalizedDyckEndpointGenFun D hD) =
      ({l | IsGeneralizedDyckPath D l ∧ l.sum = ((e₁ : ℤ), (e₂ : ℤ))}.ncard : ℤ) := by
  rw [coeff_apply_eq]
  simp

-- A path with endpoint `(e₁, e₂)` has `e₁` steps.
private theorem length_eq {l : List (ℤ × ℤ)} {e₁ e₂ : ℕ} (hl : IsGeneralizedDyckPath D l)
    (he : l.sum = ((e₁ : ℤ), (e₂ : ℤ))) : l.length = e₁ := by
  have h := sum_fst hl.1
  rw [he] at h
  simp only at h
  omega

-- 1. The coefficient at `x^0 y^0` is `1`: only the empty path ends at `(0, 0)`.
example : MvPowerSeries.coeff (Finsupp.single 0 0 + Finsupp.single 1 0)
    (generalizedDyckEndpointGenFun D hD) = 1 := by
  rw [coeff_eq]
  have : {l | IsGeneralizedDyckPath D l ∧ l.sum = (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ))} = {[]} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, he⟩
      exact List.length_eq_zero_iff.1 (length_eq hl he)
    · rintro rfl
      refine ⟨⟨by simp, fun i h1 h2 => by simp at h2; omega⟩, ?_⟩
      ext <;> simp
  rw [this, Set.ncard_singleton]
  rfl

-- 1. The coefficient at `x^1 y^1` is `1`: only the path `(1, 1)` ends at `(1, 1)`.
example : MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    (generalizedDyckEndpointGenFun D hD) = 1 := by
  rw [coeff_eq]
  have : {l | IsGeneralizedDyckPath D l ∧ l.sum = (((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ))} =
      {[(1, 1)]} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, he⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (length_eq hl he)
      rcases mem_D.1 (hl.1 a (by simp)) with rfl | rfl
      · rfl
      · simp at he
    · rintro rfl
      refine ⟨⟨by simp [D], fun i h1 h2 => ?_⟩, by simp⟩
      simp only [List.length_singleton] at h2
      obtain rfl : i = 1 := by omega
      simp
  rw [this, Set.ncard_singleton]
  rfl

-- 1. The coefficient at `x^2 y^0` is `1`: only the path `(1, 1)(1, -1)` ends at `(2, 0)`.
example : MvPowerSeries.coeff (Finsupp.single 0 2 + Finsupp.single 1 0)
    (generalizedDyckEndpointGenFun D hD) = 1 := by
  rw [coeff_eq]
  have : {l | IsGeneralizedDyckPath D l ∧ l.sum = (((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ))} =
      {[(1, 1), (1, -1)]} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, he⟩
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (length_eq hl he)
      have h1 := hl.2 1 le_rfl (by simp)
      rcases mem_D.1 (hl.1 a (by simp)) with rfl | rfl <;>
        rcases mem_D.1 (hl.1 b (by simp)) with rfl | rfl
      · simp at he
      · rfl
      · simp at h1
      · simp at h1
    · rintro rfl
      refine ⟨⟨by simp [D], fun i h1 h2 => ?_⟩, by simp⟩
      simp only [List.length_cons, List.length_nil] at h2
      interval_cases i <;> simp
  rw [this, Set.ncard_singleton]
  rfl

-- 1. The coefficient at `x^2 y^2` is `1`: only the path `(1, 1)(1, 1)` ends at `(2, 2)`.
example : MvPowerSeries.coeff (Finsupp.single 0 2 + Finsupp.single 1 2)
    (generalizedDyckEndpointGenFun D hD) = 1 := by
  rw [coeff_eq]
  have : {l | IsGeneralizedDyckPath D l ∧ l.sum = (((2 : ℕ) : ℤ), ((2 : ℕ) : ℤ))} =
      {[(1, 1), (1, 1)]} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, he⟩
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (length_eq hl he)
      rcases mem_D.1 (hl.1 a (by simp)) with rfl | rfl <;>
        rcases mem_D.1 (hl.1 b (by simp)) with rfl | rfl
      · rfl
      all_goals simp at he
    · rintro rfl
      refine ⟨⟨by simp [D], fun i h1 h2 => ?_⟩, by simp⟩
      simp only [List.length_cons, List.length_nil] at h2
      interval_cases i <;> simp
  rw [this, Set.ncard_singleton]
  rfl

-- 2. The coefficient at `x^2 y^1` is `0`: no path ends at `(2, 1)`.
example : MvPowerSeries.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
    (generalizedDyckEndpointGenFun D hD) = 0 := by
  rw [coeff_eq]
  have : {l | IsGeneralizedDyckPath D l ∧ l.sum = (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ))} = ∅ := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hl he
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (length_eq hl he)
    rcases mem_D.1 (hl.1 a (by simp)) with rfl | rfl <;>
      rcases mem_D.1 (hl.1 b (by simp)) with rfl | rfl <;> simp at he
  rw [this, Set.ncard_empty]
  rfl

-- 3. The sequence `(1, -1)(1, 1)` is not a generalized Dyck path.
example : ¬ IsGeneralizedDyckPath D [(1, -1), (1, 1)] := by
  intro h
  have h1 := h.2 1 le_rfl (by simp)
  simp at h1

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedDyckPaths
