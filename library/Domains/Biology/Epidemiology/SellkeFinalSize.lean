/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRClusterDuality
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Paths of a degree-heterogeneous Sellke epidemic

For a finite population, `finalSize` gives the limiting number removed as the first gap in
resistance order. It applies to individual paths without distributional assumptions, provided
no susceptible's resistance equals the full pressure of its predecessors.

## References

* [T. House, *Non-Markovian stochastic epidemics in extremely heterogeneous populations*
  (arXiv:1403.2878, §2.3, Def. 3 and Thm. 3)][house2014heterogeneous] (not read; unverified).
-/

@[expose] public noncomputable section

namespace Biology.Epidemiology.Sellke

open Filter Topology Finset
open scoped ENNReal NNReal
open WantedExt.Biology.SIRClusterDualityWanted (SiteState)

variable {N : ℕ} (τ : ℝ≥0) (K : Fin N → ℕ) (T : Fin N → ℝ≥0) (A Q : Fin N → ℝ≥0∞)
  (seed : Finset (Fin N)) (rank : Equiv.Perm (Fin N))

-- A records infection times, with ∞ for never infected. A zero period gives immediate removal.
def state (t : ℝ≥0) (i : Fin N) : SiteState :=
  if t < A i then .susceptible else if (t : ℝ≥0∞) < A i + T i then .infectious else .recovered

-- Time spent infectious up to t is the length of [0,t] ∩ [A i,A i + T i).
def pressure (t : ℝ≥0∞) : ℝ≥0∞ :=
  τ * ∑ i, (K i : ℝ≥0∞) * min (t - A i) (T i : ℝ≥0∞)

-- The first strict crossing is an infimum, not a minimum. The empty infimum is ∞.
def IsSellke : Prop :=
  (∀ i ∈ seed, Q i = 0 ∧ A i = 0) ∧
    ∀ i ∉ seed, A i = sInf {t : ℝ≥0∞ | t < ∞ ∧ Q i < pressure τ K T A t}

-- Ranks start at zero; ties are broken with the initial infectives first.
def Ordered : Prop :=
  ∀ i j, rank i ≤ rank j → Q i ≤ Q j ∧ (j ∈ seed → i ∈ seed)

def prefixPressure (n : ℕ) : ℝ≥0∞ :=
  τ * ∑ i with (rank i).val < n, (K i : ℝ≥0∞) * T i

-- The sentinel Q_{N+1} = ∞ makes N a candidate regardless of the sample.
def stops : Set ℕ :=
  {n | n = N ∨ ∃ i, (rank i).val = n ∧ prefixPressure τ K T rank n < Q i}

def removed (t : ℝ≥0) : ℕ :=
  #{i | state T A t i = .recovered}

private theorem continuous_pressure : Continuous (pressure τ K T A) := by
  apply (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
  refine continuous_finsetSum _ fun i _ => ?_
  exact (ENNReal.continuous_const_mul (by simp : (K i : ℝ≥0∞) ≠ ∞)).comp
    ((ENNReal.continuous_sub_right (A i)).min continuous_const)

variable {τ K T A Q seed rank}

private theorem time_mono (h : IsSellke τ K T A Q seed) (ho : Ordered Q seed rank)
    {i j : Fin N} (hij : rank i ≤ rank j) : A i ≤ A j := by
  by_cases hi : i ∈ seed
  · rw [(h.1 i hi).2]
    exact zero_le
  have hj := mt (ho i j hij).2 hi
  rw [h.2 i hi, h.2 j hj]
  exact sInf_le_sInf fun _ ht => ⟨ht.1, (ho i j hij).1.trans_lt ht.2⟩

private theorem le_prefix_of_infected (h : IsSellke τ K T A Q seed) (ho : Ordered Q seed rank)
    (i : Fin N) (hi : A i < ∞) : Q i ≤ prefixPressure τ K T rank (rank i).val := by
  by_cases hs : i ∈ seed
  · rw [(h.1 i hs).1]
    exact zero_le
  have he := h.2 i hs
  have hne : {t : ℝ≥0∞ | t < ∞ ∧ Q i < pressure τ K T A t}.Nonempty := by
    by_contra hempty
    rw [he, Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at hi
    exact lt_irrefl _ hi
  have hle : Q i ≤ pressure τ K T A (A i) := by
    rw [he]
    exact closure_minimal (s := {t : ℝ≥0∞ | t < ∞ ∧ Q i < pressure τ K T A t})
      (fun _ ht => ht.2.le) (isClosed_le continuous_const (continuous_pressure τ K T A))
      (sInf_mem_closure hne)
  refine hle.trans ?_
  unfold pressure prefixPressure
  rw [sum_filter]
  apply mul_le_mul_right
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_le_mul_right (min_le_right _ _) _
  · next hj => simp [tsub_eq_zero_of_le (time_mono h ho (le_of_not_gt hj))]

private theorem eventual_removal : ∀ᶠ t : ℝ≥0 in atTop, ∀ i, A i < ∞ → A i + T i ≤ t := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : A i < ∞
  · have hfin := ENNReal.add_lt_top.mpr ⟨hi, ENNReal.coe_lt_top (r := T i)⟩
    filter_upwards [eventually_ge_atTop (A i + T i : ℝ≥0∞).toNNReal] with t ht _
    exact (ENNReal.coe_toNNReal hfin.ne).symm.le.trans (ENNReal.coe_le_coe.mpr ht)
  · exact Eventually.of_forall fun _ hf => (hi hf).elim

-- Pathwise stopping rule, away from ties between susceptible resistance and prefix pressure.
theorem finalSize (h : IsSellke τ K T A Q seed) (ho : Ordered Q seed rank)
    (hne : ∀ i, i ∉ seed → Q i ≠ prefixPressure τ K T rank (rank i).val) :
    ∃ z, IsLeast (stops τ K T Q rank) z ∧ Tendsto (removed T A) atTop (𝓝 z) := by
  let missed : Set ℕ := {n | n = N ∨ ∃ i, (rank i).val = n ∧ A i = ∞}
  let z := sInf missed
  have hz : z ≤ N := Nat.sInf_le (s := missed) (Or.inl rfl)
  have hzmem : z = N ∨ ∃ i, (rank i).val = z ∧ A i = ∞ :=
    Nat.sInf_mem (s := missed) ⟨N, Or.inl rfl⟩
  have hbefore (i : Fin N) : A i < ∞ ↔ (rank i).val < z := by
    constructor
    · intro hi
      rcases hzmem with rfl' | ⟨j, hj, htop⟩
      · exact (rank i).isLt.trans_eq rfl'.symm
      by_contra! hle
      have hji : rank j ≤ rank i := hj.trans_le hle
      exact hi.not_ge (htop.symm.trans_le (time_mono h ho hji))
    · intro hi
      exact lt_top_iff_ne_top.mpr fun he => hi.not_ge
        (Nat.sInf_le (s := missed) (Or.inr ⟨i, rfl, he⟩))
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rcases hzmem with hN | ⟨i, hi, htop⟩
    · exact Or.inl hN
    have hs : i ∉ seed := fun hs => ENNReal.zero_ne_top ((h.1 i hs).2.symm.trans htop)
    refine Or.inr ⟨i, hi, lt_of_le_of_ne ?_ (by rw [← hi]; exact (hne i hs).symm)⟩
    obtain ⟨t, ht⟩ := (eventual_removal (A := A) (T := T)).exists
    calc
      prefixPressure τ K T rank z ≤ pressure τ K T A t := by
        unfold prefixPressure pressure
        rw [sum_filter]
        apply mul_le_mul_right
        refine sum_le_sum fun j _ => ?_
        split
        · next hj =>
          have hj' := (hbefore j).mpr hj
          rw [min_eq_right (ENNReal.le_sub_of_add_le_left hj'.ne (ht j hj'))]
        · exact zero_le
      _ ≤ Q i := by
        by_contra! hlt
        have hle : A i ≤ t := (h.2 i hs).trans_le (sInf_le ⟨ENNReal.coe_lt_top, hlt⟩)
        exact (ENNReal.coe_lt_top (r := t)).not_ge (htop.symm.trans_le hle)
  · rintro n (hn | ⟨i, rfl, hi⟩)
    · exact hz.trans_eq hn.symm
    exact le_of_not_gt fun hlt => hi.not_ge (le_prefix_of_infected h ho i ((hbefore i).mpr hlt))
  · apply Filter.EventuallyEq.tendsto
    filter_upwards [eventual_removal (A := A) (T := T)] with t ht
    have hr (i : Fin N) : state T A t i = .recovered ↔ (rank i).val < z := by
      rw [← hbefore]
      by_cases hi : A i < ∞
      · have hle : A i ≤ t := (le_self_add.trans (ht i hi))
        simp [state, not_lt.mpr hle, not_lt.mpr (ht i hi), hi]
      · simp [state, not_lt_top_iff.mp hi]
    unfold removed
    simp_rw [hr]
    refine Eq.trans ?_ (Nat.card_Iio z)
    refine card_bij (fun i _ => (rank i).val) (fun i hi => mem_Iio.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ he => rank.injective (Fin.ext he)) ?_
    intro n hn
    have hn' := mem_Iio.mp hn
    let j : Fin N := ⟨n, hn'.trans_le hz⟩
    exact ⟨rank.symm j, mem_filter.mpr ⟨mem_univ _, by simpa [j]⟩, by simp [j]⟩

end Biology.Epidemiology.Sellke
