/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DoubleAverages

/-!
# Simultaneous visits to large sets

For a map preserving a finite measure and measurable sets `K m` whose complements have summable
measures, the orbits of any two points of a suitable conull set are in `K m` at the same time
infinitely often, for all `m` large enough (`exists_conull_frequently_mem_and_mem`). This follows
from the maximal ergodic inequality.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SimultaneousVisits

open MeasureTheory Filter Topology Set
open scoped ENNReal
open DoubleAverages

variable {α : Type*} [MeasurableSpace α]

/-- Almost any two points visit large sets at the same times. Let `T` preserve a finite measure, and
let `K m` be measurable sets whose complements have summable measures. There is a conull set such
that, for any two of its points `x` and `y` and for all `m` large enough (depending on `x` and `y`),
`T^[n] x` and `T^[n] y` are both in `K m` for infinitely many `n`. -/
theorem exists_conull_frequently_mem_and_mem (μ : Measure α) [IsFiniteMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {K : ℕ → Set α} (hK : ∀ m, MeasurableSet (K m))
    (hsum : ∑' m, μ (K m)ᶜ ≠ ⊤) :
    ∃ Z' : Set α, μ Z'ᶜ = 0 ∧ ∀ x ∈ Z', ∀ y ∈ Z', ∀ᶠ m in atTop,
      ∃ᶠ n in atTop, T^[n] x ∈ K m ∧ T^[n] y ∈ K m := by
  set g : ℕ → α → ℝ := fun m ↦ (K m)ᶜ.indicator fun _ ↦ (1 : ℝ) with hg
  set B : ℕ → Set α := fun m ↦ {x | ∃ n : ℕ, (1 / 3 : ℝ) * n < birkhoffSum T (g m) n x} with hB
  have hBsum : ∑' m, μ (B m) ≠ ⊤ := by
    intro htop
    refine hsum (top_le_iff.1 ?_)
    calc ⊤ = ENNReal.ofReal (1 / 3) * ∑' m, μ (B m) := by
          rw [htop, ENNReal.mul_top (by simp)]
      _ = ∑' m, ENNReal.ofReal (1 / 3) * μ (B m) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' m, μ (K m)ᶜ := tsum_le_tsum fun m ↦
          mul_measure_exists_lt_visits_le μ hT (hK m).compl (by norm_num)
  refine ⟨{x | ∀ᶠ m in atTop, x ∉ B m}, ae_iff.1 (ae_eventually_notMem hBsum), ?_⟩
  intro x hx y hy
  filter_upwards [hx, hy] with m hxm hym
  have hle : ∀ z, z ∉ B m → ∀ n : ℕ, birkhoffSum T (g m) n z ≤ n / 3 := by
    intro z hz n
    have h1 : birkhoffSum T (g m) n z ≤ 1 / 3 * n := not_lt.1 fun h ↦ hz ⟨n, h⟩
    linarith
  rw [Filter.frequently_atTop]
  by_contra! hno
  obtain ⟨N, hN⟩ := hno
  have h1 := add_le_add (hle x hxm (3 * N + 3)) (hle y hym (3 * N + 3))
  have hnn : ∀ z, 0 ≤ g m z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have h2 : ((2 * N + 3 : ℕ) : ℝ) ≤
      birkhoffSum T (g m) (3 * N + 3) x + birkhoffSum T (g m) (3 * N + 3) y := by
    rw [birkhoffSum, birkhoffSum, ← Finset.sum_add_distrib]
    calc ((2 * N + 3 : ℕ) : ℝ) = ∑ _j ∈ Finset.Ico N (3 * N + 3), (1 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          congr 1
          omega
      _ ≤ ∑ j ∈ Finset.Ico N (3 * N + 3), (g m (T^[j] x) + g m (T^[j] y)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' := (Finset.mem_Ico.1 hj).1
          by_cases hxj : T^[j] x ∈ K m
          · have hyj : T^[j] y ∈ (K m)ᶜ := hN j hj' hxj
            have : g m (T^[j] y) = 1 := Set.indicator_of_mem hyj _
            linarith [hnn (T^[j] x)]
          · have hxj' : T^[j] x ∈ (K m)ᶜ := hxj
            have : g m (T^[j] x) = 1 := Set.indicator_of_mem hxj' _
            linarith [hnn (T^[j] y)]
      _ ≤ ∑ j ∈ Finset.range (3 * N + 3), (g m (T^[j] x) + g m (T^[j] y)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
            fun j _ _ ↦ add_nonneg (hnn _) (hnn _)
          exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  push_cast at h1 h2
  linarith

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SimultaneousVisits
