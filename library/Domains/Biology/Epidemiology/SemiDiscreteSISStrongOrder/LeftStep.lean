/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.ItoBasic
public import MathlibExt.Probability.ItoFormula
import Mathlib.Order.Interval.Set.Union

/-!
# Left-point step processes of a bounded function of a continuous process

`ProbabilityTheory.leftPointProcess g X t n` is the left-point step process
`∑_{k < n} g (X (t k / n)) 1_{(t k / n, t (k + 1) / n]}` of a process `X` on the uniform partition
of `[0, t]`. For a finite measure, a jointly measurable `X` with continuous paths and a continuous
bounded `g`, these step processes converge to `g (X)` in `L²(P ⊗ du)` on `(0, t] × Ω`
(`tendsto_integrandDist_leftPointProcess`).

`MathlibExt.Probability.ItoFormula` has this for a pre-Brownian motion `X` and a Lipschitz `g`
(`tendsto_lintegral_leftPointProcess_sub_sq`), by a bound for the second moments of the increments;
here dominated convergence replaces that bound. The proofs of `partition_monotone`,
`exists_partition_cell`, `leftPointProcess_eq_on_cell` and `measurable_leftPointProcess` closely
follow the private lemmas `partition_mono`, `partition_cell`, `leftPointProcess_on_cell` and
`leftPointProcess_measurable` of that module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem partition_monotone (t : ℝ≥0) (n : ℕ) : Monotone (fun k : ℕ ↦ t * k / n) := by
  intro i j hij
  dsimp
  gcongr

private theorem exists_partition_cell (t u : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (hu : u ∈ Set.Ioc 0 t) :
    ∃ i : Fin n, u ∈ Set.Ioc (t * (i : ℕ) / n) (t * ((i : ℕ) + 1) / n) := by
  have hu' : u ∈ Set.Ioc (t * (0 : ℕ) / n) (t * n / n) := by
    simpa [hn] using hu
  have h := Ioc_subset_biUnion_Ioc n (fun k : ℕ ↦ t * k / n) hu'
  simp only [Set.mem_iUnion, Finset.mem_range] at h
  obtain ⟨k, hk, hku⟩ := h
  exact ⟨⟨k, hk⟩, by simpa using hku⟩

private theorem leftPointProcess_eq_on_cell (g : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) {n : ℕ}
    (i : Fin n) (hu : u ∈ Set.Ioc (t * (i : ℕ) / n) (t * ((i : ℕ) + 1) / n)) (ω : Ω) :
    leftPointProcess g X t n u ω = g (X (t * (i : ℕ) / n) ω) := by
  classical
  unfold leftPointProcess
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hu _
  · intro j _ hji
    apply Set.indicator_of_notMem
    intro hj
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t * ((j : ℕ) + 1) / n ≤ t * (i : ℕ) / n := by
        simpa using partition_monotone t n (Nat.succ_le_of_lt hlt)
      exact (not_lt_of_ge (hj.2.trans hle)) hu.1
    · have hle : t * ((i : ℕ) + 1) / n ≤ t * (j : ℕ) / n := by
        simpa using partition_monotone t n (Nat.succ_le_of_lt hgt)
      exact (not_lt_of_ge (hu.2.trans hle)) hj.1
  · simp

private theorem abs_leftPointProcess_le {g : ℝ → ℝ} {C : ℝ} (hgC : ∀ x, |g x| ≤ C)
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (u : ℝ≥0) (ω : Ω) :
    |leftPointProcess g X t n u ω| ≤ C := by
  classical
  by_cases h : ∃ i : Fin n, u ∈ Set.Ioc (t * (i : ℕ) / n) (t * ((i : ℕ) + 1) / n)
  · obtain ⟨i, hi⟩ := h
    rw [leftPointProcess_eq_on_cell g X t u i hi]
    exact hgC _
  · push Not at h
    have h0 : leftPointProcess g X t n u ω = 0 := by
      unfold leftPointProcess
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (h i) _
    rw [h0, abs_zero]
    exact (abs_nonneg _).trans (hgC 0)

private theorem measurable_leftPointProcess {X : ℝ≥0 → Ω → ℝ} (hX : ∀ u, Measurable (X u))
    {g : ℝ → ℝ} (hg : Measurable g) (t : ℝ≥0) (n : ℕ) :
    Measurable fun p : ℝ × Ω ↦ leftPointProcess g X t n p.1.toNNReal p.2 := by
  classical
  apply Finset.measurable_sum
  intro i _
  let s := Set.Ioc (t * (i : ℕ) / n) (t * ((i : ℕ) + 1) / n)
  have hs : MeasurableSet ((fun p : ℝ × Ω ↦ p.1.toNNReal) ⁻¹' s) :=
    measurableSet_Ioc.preimage (measurable_real_toNNReal.comp measurable_fst)
  have hf : Measurable (fun p : ℝ × Ω ↦ g (X (t * (i : ℕ) / n) p.2)) :=
    hg.comp ((hX _).comp measurable_snd)
  convert hf.indicator hs using 1
  ext p
  by_cases hp : p.1.toNNReal ∈ s <;> simp [s, Set.indicator, hp]

/-- **Left-point approximation.** For a finite measure, a jointly measurable process `X` with
continuous paths and a continuous function `g` bounded by `C`, the left-point step processes of
`g (X)` converge to `g (X)` in `L²(P ⊗ du)` on `(0, t] × Ω`. -/
theorem tendsto_integrandDist_leftPointProcess {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hXm : Measurable fun p : ℝ × Ω ↦ X p.1.toNNReal p.2)
    (hXc : ∀ ω, Continuous fun u ↦ X u ω) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hgC : ∀ x, |g x| ≤ C) (t : ℝ≥0) :
    Tendsto (fun n ↦ integrandDist P (leftPointProcess g X t n) (fun u ω ↦ g (X u ω)) t) atTop
      (𝓝 0) := by
  have hX (u : ℝ≥0) : Measurable (X u) := by
    have h := hXm.comp ((measurable_const (a := (u : ℝ))).prodMk measurable_id)
    simpa only [Function.comp_def, Real.toNNReal_coe, id] using h
  have hgX : Measurable fun p : ℝ × Ω ↦ g (X p.1.toNNReal p.2) := hg.measurable.comp hXm
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  have hbd (ω : Ω) (n : ℕ) (u : ℝ≥0) :
      |leftPointProcess g X t n u ω| ≤ C * (1 + |g (X u ω)|) :=
    (abs_leftPointProcess_le hgC X t n u ω).trans
      (le_mul_of_one_le_right hC (le_add_of_nonneg_right (abs_nonneg _)))
  refine tendsto_energy_sub_of_dominated (Y := leftPointProcess g X t)
    (H := fun u ω ↦ g (X u ω)) (measurable_leftPointProcess hX hg.measurable t) hgX hC
    (Eventually.of_forall hbd)
    (energy_ne_top_of_bounded (X := fun u ω ↦ g (X u ω)) (fun _ _ ↦ hgC _) t)
    (Eventually.of_forall fun ω v hv ↦ ?_)
  -- the left end points of the cells that contain `v` converge to `v`
  have hcell (n : ℕ) (hn : n ≠ 0) := exists_partition_cell t v hn hv
  choose i hi using hcell
  let a : ℕ → ℝ≥0 := fun n ↦ if hn : n ≠ 0 then t * (i n hn : ℕ) / n else 0
  have ha_eq (n : ℕ) (hn : n ≠ 0) : a n = t * (i n hn : ℕ) / n := by simp [a, hn]
  have hstep : ∀ᶠ n in atTop, leftPointProcess g X t n v ω = g (X (a n) ω) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [ha_eq n hn]
    exact leftPointProcess_eq_on_cell g X t v (i n hn) (hi n hn) ω
  have ha : Tendsto a atTop (𝓝 v) := by
    rw [← NNReal.tendsto_coe]
    have hlo : ∀ᶠ n in atTop, (v : ℝ) - t / n ≤ (a n : ℝ) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have h2 := (hi n hn).2
      have h2' : (v : ℝ) ≤ (t : ℝ) * ((i n hn : ℕ) + 1) / n := by exact_mod_cast h2
      have : (t : ℝ) * ((i n hn : ℕ) + 1) / n = (a n : ℝ) + t / n := by
        rw [ha_eq n hn]
        simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
        ring
      linarith
    have hhi : ∀ᶠ n in atTop, (a n : ℝ) ≤ v := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [ha_eq n hn]
      exact_mod_cast (hi n hn).1.le
    have hlim : Tendsto (fun n : ℕ ↦ (v : ℝ) - t / n) atTop (𝓝 v) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo hhi
  exact (((hg.comp (hXc ω)).tendsto v).comp ha).congr' (hstep.mono fun n hn ↦ hn.symm)

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
