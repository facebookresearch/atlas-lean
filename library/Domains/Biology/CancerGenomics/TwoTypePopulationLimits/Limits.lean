/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Extinction
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Superposing independent founders

Decompose the living set by its first coordinate. This works both for simultaneous founders
and for the time-shifted clones in the mutation count.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise
local notation "P" => BirthDeathTumourTree.noiseLaw 0
local notation "Q" => Measure.infinitePi (fun _ : ℕ ↦ P)

variable {b d t : ℝ} {s : ℕ → ℝ≥0∞} {y : ℕ → Ω}

private theorem row_birth (b d : ℝ) (y : ℕ → Ω) (i : ℕ) (p : List Bool) :
    (IsBorn (i + 1) b d (rows y) i p ↔ IsBorn 1 b d (y i) 0 p) ∧
    birthTime b d (rows y) i p = birthTime b d (y i) 0 p := by
  induction p with
  | nil => simp [IsBorn, birthTime]
  | cons a p ih =>
    simp only [IsBorn, birthTime, ih.1, ih.2, Divides, lifetime, rows, iff_self, and_self]

private theorem row_alive (hg : 0 < b + d) (i : ℕ) (p : List Bool) :
    (i, p) ∈ living s b d (rows y) t ↔
      i ∈ roots s t ∧ IsAlive 1 b d (y i) (t - (s i).toReal) (0, p) := by
  have hn := birthTime_nonneg hg (y i) 0 p
  have he : lifetime b d (rows y) (i, p) = lifetime b d (y i) (0, p) := rfl
  simp only [living, mem_ofPred_eq, eligible, Born, start, finish, roots, IsAlive, BornBy,
    (row_birth b d y i p).1, (row_birth b d y i p).2, he]
  grind

/-- With positive total rate and locally finite births, the scheduled population is the
sum of the shifted populations over the finite set of entered roots. -/
public theorem living_rows (hg : 0 < b + d) (hf : LocallyFinite s b d (rows y))
    (R : Finset ℕ) (hR : roots s t = ↑R) :
    (living s b d (rows y) t).ncard = ∑ i ∈ R, popSize 1 b d (t - (s i).toReal) (y i) := by
  let A := fun i ↦ {c ∈ living s b d (rows y) t | c.1 = i}
  have hun : living s b d (rows y) t = ⋃ i ∈ (R : Set ℕ), A i := by
    ext ⟨i,p⟩
    simp only [A, mem_iUnion, mem_ofPred_eq]
    constructor
    · exact fun h ↦ ⟨i, hR ▸ ((row_alive hg i p).mp h).1, h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  have hdis : (R : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h (hi.2.symm.trans hj.2)
  have hfi (i) (_ : i ∈ (R : Set ℕ)) : (A i).Finite :=
    (hf.finite_living t).subset fun _ h ↦ h.1
  rw [hun, R.finite_toSet.ncard_biUnion hfi hdis, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hr : i ∈ roots s t := by rw [hR]; exact hi
  unfold popSize
  apply ncard_congr (fun c _ ↦ (0, c.2))
  · rintro ⟨j,p⟩ ⟨hc, hj⟩
    change j = i at hj
    subst j
    exact ((row_alive hg i p).mp hc).2
  · rintro ⟨j,p⟩ ⟨k,r⟩ ⟨_, hj⟩ ⟨_, hk⟩ he
    exact Prod.ext (hj.trans hk.symm) (Prod.mk.inj he).2
  · rintro ⟨j,p⟩ h
    have hj : j < 1 := isBorn_lt h.1.1
    have : j = 0 := by omega
    subst j
    exact ⟨(i, p), ⟨(row_alive hg i p).mpr ⟨hr, h⟩, rfl⟩, rfl⟩

private theorem initial_rows (hg : 0 < b + d) (n : ℕ) (hf : LocallyFinite (initial n) b d (rows y))
    (ht : 0 ≤ t) :
    popSize n b d t (rows y) = ∑ i ∈ Finset.range n, popSize 1 b d t (y i) := by
  have hR : roots (initial n) t = ↑(Finset.range n) := by
    ext i
    by_cases h : i < n <;> simp [roots, initial, ht, h]
  rw [popSize, ← living_initial, living_rows hg hf _ hR]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [initial, Finset.mem_range.mp hi]

/-- Almost surely, with nonnegative rates and positive growth, every row has locally finite
births, the normalized one-founder limit and its extinction characterization. -/
public theorem rows_good (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ y ∂Q, ∀ i, LocallyFinite (initial 1) b d (y i) ∧ 0 ≤ value 1 b d (y i) ∧
      Tendsto (fun t ↦ exp (-(b - d) * t) * popSize 1 b d t (y i)) atTop (𝓝 (value 1 b d (y i))) ∧
      (value 1 b d (y i) = 0 ↔ extinct 1 b d (y i)) := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have he : MeasurePreserving (fun y : ℕ → Ω ↦ y i) Q P :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  filter_upwards [he.quasiMeasurePreserving.ae (initial_limit 1 hb hd hr),
    he.quasiMeasurePreserving.ae (single_zero hb hd hr)] with y h h'
  exact ⟨h.1, h.2.1, h.2.2.1, h'⟩

private theorem sum_law (n : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    HasLaw (fun y : ℕ → Ω ↦ ∑ i ∈ Finset.range n, value 1 b d (y i))
      (wildLimitLaw ((b - d) / b) n) Q := by
  let F := fun i (y : ℕ → Ω) ↦ value 1 b d (y i)
  let p := (b - d) / b
  have hv := measurable_value 1 b d
  have h : iIndepFun F Q := iIndepFun_infinitePi (X := fun _ ↦ value 1 b d) fun _ ↦ hv
  have hm (i) : Measurable (F i) := hv.comp (measurable_pi_apply i)
  have hl (i) : HasLaw (F i) (wildLimitFactorLaw p) Q :=
    (single_law hb hd hr).comp
      (X := fun y : ℕ → Ω ↦ y i) ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval _ _⟩
  have h₁ : IsProbabilityMeasure (wildLimitFactorLaw p) :=
    (hl 0).isProbabilityMeasure_iff.mp inferInstance
  suffices hsum : HasLaw (∑ i ∈ Finset.range n, F i) (wildLimitLaw p n) Q by
    exact hsum.congr (Eventually.of_forall fun y ↦ by rw [Finset.sum_apply])
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    change Measure.map (fun _ : ℕ → Ω ↦ (0 : ℝ)) Q = Measure.dirac 0
    rw [Measure.map_const, measure_univ, one_smul]
  | succ n ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := wildLimitFactorLaw p) n
    rw [Finset.sum_range_succ]
    exact IndepFun.hasLaw_add (μ := (wildLimitFactorLaw p).convPow n) ih (hl n)
      (h.indepFun_sum_range_succ hm n)

private theorem value_rows (n : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    ∀ᵐ y ∂Q, value n b d (rows y) = ∑ i ∈ Finset.range n, value 1 b d (y i) := by
  filter_upwards [rows_good hb hd hr,
    rows_preserving.quasiMeasurePreserving.ae (initial_limit n hb hd hr)] with y hy hw
  have hs := tendsto_finsetSum (Finset.range n) fun i _ ↦ (hy i).2.2.1
  refine tendsto_nhds_unique hw.2.2.1 (hs.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [initial_rows (by linarith) n hw.1 ht, Nat.cast_sum, Finset.mul_sum]

/-- With nonnegative rates and positive growth, the limit from `n` founders has the `n`-fold
factor law and vanishes exactly on integer-time extinction almost surely. -/
public theorem initial_law (n : ℕ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) :
    HasLaw (value n b d) (wildLimitLaw ((b - d) / b) n) P ∧
    ∀ᵐ w ∂P, value n b d w = 0 ↔ extinct n b d w := by
  have hm := measurable_value n b d
  constructor
  · have hl : HasLaw (value n b d ∘ rows) (wildLimitLaw ((b - d) / b) n) Q :=
      (sum_law n hb hd hr).congr (value_rows n hb hd hr)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [← hl.map_eq, ← Measure.map_map hm rows_preserving.measurable, rows_preserving.map_eq]
  · have he : Measurable fun w ↦ value n b d w = 0 ↔ extinct n b d w :=
      Measurable.iff (measurableSet_setOfPred.mp (measurableSet_eq_fun hm measurable_const))
        (measurable_extinct n b d)
    apply (rows_preserving.hasLaw.ae_iff he).mp
    filter_upwards [rows_good hb hd hr, value_rows n hb hd hr,
      rows_preserving.quasiMeasurePreserving.ae (initial_limit n hb hd hr)] with y hy hs hw
    rw [hs, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ (hy i).2.1)]
    have h (m : ℕ) := initial_rows (by linarith) n hw.1 (Nat.cast_nonneg (α := ℝ) m)
    constructor
    · intro hz
      have ht : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Finset.range n, popSize 1 b d m (y i) = 0 := by
        refine (Finset.eventually_all _).mpr fun i hi ↦ ?_
        obtain ⟨k, hk⟩ := (hy i).2.2.2.mp (hz i hi)
        filter_upwards [eventually_ge_atTop k] with m hm'
        exact stays_zero (hy i).1 (Nat.cast_nonneg _) hk (Nat.cast_le.mpr hm')
      obtain ⟨m, hm'⟩ := ht.exists
      exact ⟨m, (h m).trans (Finset.sum_eq_zero hm')⟩
    · rintro ⟨m, hm'⟩ i hi
      rw [h m, Finset.sum_eq_zero_iff] at hm'
      exact (hy i).2.2.2.mpr ⟨m, hm' i hi⟩

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
