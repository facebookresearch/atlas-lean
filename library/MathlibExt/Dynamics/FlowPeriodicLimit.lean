/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.CharP.Defs

/-!
# Limits of periodic points of a flow with vanishing periods

Let `ϕ` be a continuous flow of `ℝ` on a Hausdorff space. If points `xₙ → z` are periodic with
periods `τₙ > 0` and `τₙ → 0`, then `z` is a fixed point of the flow. For `t > 0`, write
`t = kₙ τₙ + rₙ` with `0 ≤ rₙ < τₙ`; then `ϕ t xₙ = ϕ rₙ xₙ → z` while `ϕ t xₙ → ϕ t z`.
-/

@[expose] public section

namespace Flow

/-- If periodic points `xₙ` of a flow, with periods `τₙ > 0` tending to `0`, converge to `z`, then
`z` is fixed by the flow. -/
theorem apply_eq_self_of_tendsto_of_isPeriodic {X : Type*} [TopologicalSpace X] [T2Space X]
    (ϕ : Flow ℝ X) (z : X) (x : ℕ → X) (τ : ℕ → ℝ)
    (hx_lim : Filter.Tendsto x Filter.atTop (nhds z))
    (hτ_pos : ∀ n, 0 < τ n)
    (hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0))
    (hperiod : ∀ n, ϕ (τ n) (x n) = x n) :
    ∀ t : ℝ, ϕ t z = z := by
  set F : X → ℝ → X := fun y t => ϕ t y with hF
  have hF_cont : Continuous (fun p : X × ℝ => F p.1 p.2) :=
    ϕ.cont'.comp continuous_swap
  have hF_zero : ∀ y, F y 0 = y := fun y => ϕ.map_zero_apply y
  have hF_add : ∀ y s t, F (F y s) t = F y (s + t) := fun y s t => by
    simp only [hF]
    rw [add_comm, ϕ.map_add]
  change ∀ t : ℝ, F z t = z
  have hperiod : ∀ n, F (x n) (τ n) = x n := hperiod
  clear_value F
  have iter : ∀ n (k : ℕ), F (x n) (↑k * τ n) = x n := by
    intro n k
    induction k with
    | zero => simp [hF_zero]
    | succ k ih =>
      have heq : (↑(k + 1) : ℝ) * τ n = ↑k * τ n + τ n := by push_cast; ring
      rw [heq, ← hF_add, ih, hperiod]
  suffices hpos : ∀ t : ℝ, 0 < t → F z t = z by
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h1 := hpos (-t) (neg_pos.mpr ht)
      have h2 := hF_add z (-t) t
      rw [show -t + t = (0 : ℝ) from neg_add_cancel t] at h2
      rw [h1, hF_zero] at h2
      exact h2
    · rw [ht, hF_zero]
    · exact hpos t ht
  intro t₀ ht₀
  by_contra hne
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hzU₁, hFzU₂, hdisj⟩ :=
    t2_separation (Ne.symm hne)
  have hg_cont : Continuous (fun y => F y t₀) :=
    hF_cont.comp (Continuous.prodMk continuous_id continuous_const)
  have hFt₀_lim : Filter.Tendsto (fun n => F (x n) t₀) Filter.atTop (nhds (F z t₀)) :=
    (hg_cont.tendsto z).comp hx_lim
  have hev_U₂ : ∀ᶠ n in Filter.atTop, F (x n) t₀ ∈ U₂ :=
    hFt₀_lim.eventually (hU₂_open.mem_nhds hFzU₂)
  set kn : ℕ → ℕ := fun n => ⌊t₀ / τ n⌋₊
  set rn : ℕ → ℝ := fun n => t₀ - ↑(kn n) * τ n
  have hrn_nonneg : ∀ n, 0 ≤ rn n := by
    intro n
    have h : (↑(kn n) : ℝ) ≤ t₀ / τ n :=
      Nat.floor_le (le_of_lt (div_pos ht₀ (hτ_pos n)))
    have h2 : ↑(kn n) * τ n ≤ t₀ := by
      rwa [le_div_iff₀ (hτ_pos n)] at h
    linarith
  have hrn_lt : ∀ n, rn n < τ n := by
    intro n
    have h := Nat.lt_floor_add_one (t₀ / τ n)
    have h2 : t₀ < (↑(kn n) + 1) * τ n := by
      rwa [div_lt_iff₀ (hτ_pos n)] at h
    have h3 : (↑(kn n) + 1) * τ n = ↑(kn n) * τ n + τ n := by ring
    linarith
  have hrn_lim : Filter.Tendsto rn Filter.atTop (nhds 0) :=
    squeeze_zero hrn_nonneg (fun n => le_of_lt (hrn_lt n)) hτ_lim
  have hFt₀_eq : ∀ n, F (x n) t₀ = F (x n) (rn n) := by
    intro n
    have heq : t₀ = ↑(kn n) * τ n + rn n := by simp [rn]
    conv_lhs => rw [heq]
    rw [← hF_add, iter]
  have hFr_lim : Filter.Tendsto (fun n => F (x n) (rn n)) Filter.atTop (nhds z) := by
    have hprod : Filter.Tendsto (fun n => (x n, rn n)) Filter.atTop (nhds (z, 0)) :=
      Filter.Tendsto.prodMk_nhds hx_lim hrn_lim
    have hcont_at : Filter.Tendsto (fun p : X × ℝ => F p.1 p.2) (nhds (z, 0)) (nhds (F z 0)) :=
      hF_cont.continuousAt
    rw [hF_zero] at hcont_at
    exact hcont_at.comp hprod
  have hev_U₁ : ∀ᶠ n in Filter.atTop, F (x n) t₀ ∈ U₁ := by
    have h : ∀ᶠ n in Filter.atTop, F (x n) (rn n) ∈ U₁ :=
      hFr_lim.eventually (hU₁_open.mem_nhds hzU₁)
    exact h.mono (fun n hn => (hFt₀_eq n).symm ▸ hn)
  have hev_both := hev_U₁.and hev_U₂
  obtain ⟨n, hn₁, hn₂⟩ := hev_both.exists
  exact absurd hn₂ (Set.disjoint_left.mp hdisj hn₁)

end Flow
