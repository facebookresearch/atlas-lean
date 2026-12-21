/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.Compact

/-!
# A Lyapunov bound for the probability of hitting a closed set

At a hit the energy is at least `a`. A nonnegative integrable majorant for the energy at the
capped first hit therefore gives a probability bound, uniform in the time horizon.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace MeasureTheory

/-- Let `X` have almost surely continuous paths in a topological space, `S` be closed, and `μ`
be a finite measure. Let the real energy `V` be at least `a > 0` on `S`. For each nonnegative
real time `T`,
suppose an integrable random variable `Y T` is nonnegative almost everywhere, majorizes the
energy at the first hit of `S` in `[0,T]` (or at `T` if there is no hit), and has integral at
most `b`. Then `a` times the outer measure of ever hitting `S` is at most `b`.

Sources: Derived here by the first-hitting-time argument and Markov's inequality; see R. Z.
Khasminskii, *Stochastic Stability of Differential Equations*, 2nd ed., Chapter V, §2. -/
theorem mul_measureReal_ever_hits_le_of_stopped_majorant
    {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℝ≥0 → Ω → E} (hX : ∀ᵐ ω ∂μ, Continuous fun t => X t ω) {S : Set E} (hS : IsClosed S)
    {V : E → ℝ} {a b : ℝ} (ha : 0 < a) (hlevel : ∀ x ∈ S, a ≤ V x)
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ T, Integrable (Y T) μ) (hpos : ∀ T, 0 ≤ᵐ[μ] Y T)
    (hdom : ∀ T ω, V (X (hittingBtwn X S 0 T ω) ω) ≤ Y T ω)
    (hmean : ∀ T, ∫ ω, Y T ω ∂μ ≤ b) :
    a * μ.real {ω | ∃ t, X t ω ∈ S} ≤ b := by
  let A (T : ℝ≥0) := {ω | ∃ t ∈ Icc 0 T, X t ω ∈ S}
  have bound (T : ℝ≥0) : a * μ.real (A T) ≤ b := by
    have hsub : A T ≤ᵐ[μ] {ω | a ≤ Y T ω} := by
      filter_upwards [hX] with ω hcont
      rintro ⟨t, ht, hmem⟩
      have hne : (Icc 0 T ∩ (fun s => X s ω) ⁻¹' S).Nonempty := ⟨t, ht, hmem⟩
      have hc : IsCompact (Icc 0 T ∩ (fun s => X s ω) ⁻¹' S) :=
        isCompact_Icc.inter_right (hS.preimage hcont)
      have hhit : X (hittingBtwn X S 0 T ω) ω ∈ S := by
        rw [hittingBtwn, ite_eq_left ⟨t, ht, hmem⟩]
        exact (hc.sInf_mem hne).2
      exact (hlevel _ hhit).trans (hdom T ω)
    have hle : μ.real (A T) ≤ μ.real {ω | a ≤ Y T ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact (mul_le_mul_of_nonneg_left hle ha.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (hpos T) (hY T) a).trans (hmean T))
  have hmono : Monotone A := by
    rintro s t hst ω ⟨u, hu, hmem⟩
    exact ⟨u, ⟨hu.1, hu.2.trans hst⟩, hmem⟩
  have hU : ⋃ T, A T = {ω | ∃ t, X t ω ∈ S} := by
    ext ω
    constructor
    · intro h
      obtain ⟨_, t, _, ht⟩ := mem_iUnion.mp h
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact mem_iUnion.mpr ⟨t, t, ⟨bot_le, le_rfl⟩, ht⟩
  have hlim : Tendsto (fun T => μ.real (A T)) atTop (𝓝 (μ.real (⋃ T, A T))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  rw [← hU]
  exact le_of_tendsto' (hlim.const_mul a) bound

end MeasureTheory
