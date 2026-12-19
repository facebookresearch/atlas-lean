/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic approximation of stopping times

For a time `r : ℝ≥0`, the dyadic upper approximations `⌈2ⁿ r⌉ / 2ⁿ` lie above `r`, within
`(1 / 2) ^ n` of it, and converge to it. For a stopping time `τ` with values in `WithTop ℝ≥0`, the
event `{τ < ∞, ⌈2ⁿ τ⌉ = k}`, on which `τ` is finite and its approximation of level `n` equals the
grid point `k / 2ⁿ`, meets each event of the σ-algebra at `τ` in an event of the σ-algebra at
time `k / 2ⁿ`. This is the dyadic approximation in the classical proof that Feller processes are
strong Markov. The file also records two facts this proof uses: a strongly adapted process with
continuous paths is jointly measurable, a special case of
`MeasureTheory.measurable_uncurry_of_continuous_of_measurable`; and for a jointly measurable
process `X`, a measurable random time `ρ` and a continuous function `g` on `[0, 1]`, the reading
`ω ↦ g (projIcc 0 1 (X (ρ ω) ω))` is measurable, and integrable for every finite measure.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), ch. 4, Thm. 2.7.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal unitInterval

namespace MathlibExt.Probability.DyadicStoppingTime

noncomputable section

/-- The dyadic upper approximation `⌈2ⁿ r⌉ / 2ⁿ` of a time `r`. -/
def dyadicUp (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  (⌈(2 : ℝ≥0) ^ n * r⌉₊ : ℝ≥0) / 2 ^ n

/-- A time is at most each of its dyadic upper approximations. -/
theorem le_dyadicUp (n : ℕ) (r : ℝ≥0) : r ≤ dyadicUp n r := by
  unfold dyadicUp
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

/-- The dyadic upper approximation of level `n` exceeds the time by at most `(1 / 2) ^ n`. -/
theorem dyadicUp_le (n : ℕ) (r : ℝ≥0) : dyadicUp n r ≤ r + (1 / 2) ^ n := by
  unfold dyadicUp
  rw [div_le_iff₀ (by positivity), add_mul, div_pow, one_pow,
    div_mul_cancel₀ _ (by positivity), mul_comm r]
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The dyadic upper approximations of a time converge to it. -/
theorem tendsto_dyadicUp (r : ℝ≥0) :
    Tendsto (fun n => dyadicUp n r) atTop (𝓝 r) := by
  have h : Tendsto (fun n : ℕ => r + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 r) := by
    simpa using tendsto_const_nhds.add
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (le_dyadicUp · r)
    (dyadicUp_le · r)

/-- The dyadic upper approximation of level `n` is a measurable function of the time. -/
theorem measurable_dyadicUp (n : ℕ) : Measurable (dyadicUp n) := by
  unfold dyadicUp
  exact (measurable_from_nat.comp (Nat.measurable_ceil.comp
    (measurable_const.mul measurable_id))).div_const _

@[simp]
private theorem untopA_coe (r : ℝ≥0) : (r : WithTop ℝ≥0).untopA = r :=
  WithTop.untopD_coe _ r

/-- The dyadic grid point `k / 2ⁿ`. -/
def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

/-- The grid points of a fixed level are monotone in the index. -/
theorem grid_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : grid n j ≤ grid n k := by
  unfold grid
  gcongr

/-- An extended time `a` lies at or below the grid point `m / 2ⁿ` exactly when it is finite and
`⌈2ⁿ a⌉ ≤ m`. -/
theorem le_grid_iff (n m : ℕ) (a : WithTop ℝ≥0) :
    a ≤ (grid n m : WithTop ℝ≥0) ↔ a ≠ ⊤ ∧ ⌈(2 : ℝ≥0) ^ n * a.untopA⌉₊ ≤ m := by
  induction a with
  | top => simpa using WithTop.not_top_le_coe (grid n m)
  | coe r =>
    simp only [WithTop.coe_le_coe, ne_eq, WithTop.coe_ne_top, not_false_eq_true,
      untopA_coe, true_and, Nat.ceil_le, grid]
    rw [le_div_iff₀ (by positivity), mul_comm]

/-- States are read in `[0, 1]` through `Set.projIcc`. -/
local notation "toI" => projIcc (0 : ℝ) 1 zero_le_one

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

/-- A process with continuous paths that is strongly adapted to a filtration is jointly
measurable in time and outcome. This is the special case of
`MeasureTheory.measurable_uncurry_of_continuous_of_measurable` in which each `X t` is measurable
because it is `ℱ t`-strongly measurable and `ℱ t ≤ mΩ`. -/
theorem measurable_uncurry_of_continuous_of_stronglyAdapted (hcont : ∀ ω, Continuous fun t => X t ω)
    (hadapt : StronglyAdapted ℱ X) : Measurable (Function.uncurry X) :=
  measurable_uncurry_of_continuous_of_measurable hcont fun t =>
    ((hadapt t).mono (ℱ.le t)).measurable

/-- For a jointly measurable process `X`, a measurable random time `ρ` and a continuous function
`g` on `[0, 1]`, the reading `ω ↦ g (projIcc 0 1 (X (ρ ω) ω))` is measurable. -/
theorem measurable_comp_projIcc_time (hX : Measurable (Function.uncurry X)) {ρ : Ω → ℝ≥0}
    (hρ : Measurable ρ) (g : C(I, ℝ)) : Measurable fun ω => g (toI (X (ρ ω) ω)) :=
  (g.continuous.comp continuous_projIcc).measurable.comp (hX.comp (hρ.prodMk measurable_id))

/-- For a finite measure, a measurable `F` and a continuous function `g` on `[0, 1]`, the function
`ω ↦ g (projIcc 0 1 (F ω))` is integrable. -/
theorem integrable_comp_projIcc [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Measurable F)
    (g : C(I, ℝ)) : Integrable (fun ω => g (toI (F ω))) μ :=
  Integrable.of_bound
    ((g.continuous.comp continuous_projIcc).measurable.comp hF).aestronglyMeasurable
    ‖g‖ (Eventually.of_forall fun _ => g.norm_coe_le_norm _)

/-- For a finite measure, a jointly measurable process `X`, a measurable random time `ρ` and a
continuous function `g` on `[0, 1]`, the reading `ω ↦ g (projIcc 0 1 (X (ρ ω) ω))` is
integrable. -/
theorem integrable_comp_projIcc_time [IsFiniteMeasure μ] (hX : Measurable (Function.uncurry X))
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) (g : C(I, ℝ)) :
    Integrable (fun ω => g (toI (X (ρ ω) ω))) μ :=
  integrable_comp_projIcc (hX.comp (hρ.prodMk measurable_id)) g

/-- Where the random time `τ` is finite, the value of `X` stopped at `τ + t` is the value of `X`
at the time `(τ ω).untopA + t`. -/
theorem stoppedValue_add_of_ne_top {ω : Ω} (hω : τ ω ≠ ⊤) (t : ℝ≥0) :
    stoppedValue X (fun ω => τ ω + t) ω = X ((τ ω).untopA + t) ω := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
  simp only [stoppedValue, ← hr, ← WithTop.coe_add, untopA_coe]

/-- The event `{τ < ∞, ⌈2ⁿ τ⌉ = k}` on which the dyadic approximation of `τ` equals `k / 2ⁿ`. -/
def dyadicSet (τ : Ω → WithTop ℝ≥0) (n k : ℕ) : Set Ω :=
  {ω | τ ω ≠ ⊤ ∧ ⌈(2 : ℝ≥0) ^ n * (τ ω).untopA⌉₊ = k}

/-- For a stopping time `τ` and an event `A` of the σ-algebra at `τ`, the event
`A ∩ {τ < ∞, ⌈2ⁿ τ⌉ = k}` is measurable at the time `k / 2ⁿ`. -/
theorem measurableSet_inter_dyadicSet (hτ : IsStoppingTime ℱ τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) (n k : ℕ) :
    MeasurableSet[ℱ (grid n k)] (A ∩ dyadicSet τ n k) := by
  cases k with
  | zero =>
    have h : A ∩ dyadicSet τ n 0 = A ∩ {ω | τ ω ≤ grid n 0} := by
      ext ω
      simp only [dyadicSet, mem_inter_iff, mem_ofPred_eq, le_grid_iff, Nat.le_zero]
    rw [h]
    exact hA.2 _
  | succ j =>
    have h : A ∩ dyadicSet τ n (j + 1) =
        (A ∩ {ω | τ ω ≤ grid n (j + 1)}) ∩ {ω | τ ω ≤ grid n j}ᶜ := by
      ext ω
      simp only [dyadicSet, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, le_grid_iff]
      by_cases hω : τ ω = ⊤
      · simp [hω]
      · simp only [ne_eq, hω, not_false_eq_true, true_and]
        constructor
        · rintro ⟨ha, hk⟩
          exact ⟨⟨ha, hk.le⟩, by omega⟩
        · rintro ⟨⟨ha, hk⟩, hj⟩
          exact ⟨ha, by omega⟩
    rw [h]
    exact (hA.2 _).inter ((ℱ.mono (grid_mono n j.le_succ) _ (hτ _)).compl)

/-- On the event `{τ < ∞, ⌈2ⁿ τ⌉ = k}`, the dyadic upper approximation of `τ` is the grid
point `k / 2ⁿ`. -/
theorem dyadicUp_of_mem_dyadicSet {n k : ℕ} {ω : Ω} (hω : ω ∈ dyadicSet τ n k) :
    dyadicUp n (τ ω).untopA = grid n k := by
  simp only [dyadicUp, grid, hω.2]
end

end MathlibExt.Probability.DyadicStoppingTime
