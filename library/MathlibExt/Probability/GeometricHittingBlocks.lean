/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# A geometric bound for finite-history hitting events

Let `D n` be decreasing unfinished events under a probability law on discrete-time paths in a
measurable space. Each event is observable by time `n`. Suppose an unfinished path has positive
natural rank, bounded almost surely by `K`. A good step, observable by time `n + 1`, almost surely
lowers the rank or takes it to zero. If every event observable by time `n` keeps at least a
fraction `p ∈ (0, 1]` of its mass on good steps, then each `K`-step block leaves at most a fraction
`1 - p ^ K` unfinished. No independence or Markov hypothesis is required.
-/

@[expose] public section

namespace MeasureTheory.FiniteHistoryBlocks
open Set Filter Topology
open scoped ENNReal

/-- A path event measurable from coordinates `0, …, n`: it is the preimage of a measurable set
of length-`n + 1` prefixes. -/
def Past {Y : Type*} [MeasurableSpace Y] (n : ℕ) (C : Set (ℕ → Y)) : Prop :=
  ∃ B : Set (Fin (n + 1) → Y), MeasurableSet B ∧ C = (fun z i => z (i : ℕ)) ⁻¹' B

private theorem past_meas {Y : Type*} [MeasurableSpace Y] {n : ℕ} {C : Set (ℕ → Y)} (h : Past n C) :
    MeasurableSet C := by
  obtain ⟨B, hB, rfl⟩ := h
  exact hB.preimage (Measurable.of_eval fun i => measurable_pi_apply (i : ℕ))

private theorem past_mono {Y : Type*} [MeasurableSpace Y] {n m : ℕ} (hnm : n ≤ m)
    {C : Set (ℕ → Y)} (h : Past n C) : Past m C := by
  obtain ⟨B, hB, rfl⟩ := h
  let r (H : Fin (m + 1) → Y) (i : Fin (n + 1)) := H (i.castLE (Nat.succ_le_succ hnm))
  exact ⟨r ⁻¹' B, hB.preimage (Measurable.of_eval fun _ => measurable_pi_apply _), rfl⟩

private theorem past_inter {Y : Type*} [MeasurableSpace Y] {n : ℕ} {C D : Set (ℕ → Y)} (h :
    Past n C) (g : Past n D) :
    Past n (C ∩ D) := by
  obtain ⟨B, hB, rfl⟩ := h
  obtain ⟨A, hA, rfl⟩ := g
  exact ⟨B ∩ A, hB.inter hA, rfl⟩

private def runBlock {Y : Type*} (D good : ℕ → Set (ℕ → Y)) (n : ℕ) : ℕ → Set (ℕ → Y)
  | 0 => D n
  | j + 1 => runBlock D good n j ∩ good (n + j)

/-- Let `P` be a probability law and `D n` decreasing events observable by time `n`. On `D n`,
assume `0 < r n` and almost surely `r n ≤ K`. On each `good n`, observable by `n + 1`, the next
rank almost surely drops or equals zero. If every prefix event `C` satisfies
`P(C ∩ good n) ≥ p * P(C)` for `0 < p ≤ 1`, then `P(D (n + K)) ≤ (1 - p ^ K) * P(D n)` and the
probability of remaining unfinished forever is zero. -/
theorem geometric_blocks {Y : Type*} [MeasurableSpace Y] (P : Measure (ℕ → Y))
    [IsProbabilityMeasure P]
    (r : ℕ → (ℕ → Y) → ℕ) (D good : ℕ → Set (ℕ → Y)) (K : ℕ) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hD : ∀ n, Past n (D n)) (hG : ∀ n, Past (n + 1) (good n))
    (hanti : Antitone D) (hpos : ∀ n z, z ∈ D n → 0 < r n z)
    (hbound : ∀ n, ∀ᵐ z ∂P, z ∈ D n → r n z ≤ K)
    (hdrop : ∀ n, ∀ᵐ z ∂P, z ∈ good n → r (n + 1) z = 0 ∨ r (n + 1) z < r n z)
    (hchance : ∀ n C, Past n C → p * P.real C ≤ P.real (C ∩ good n)) :
    (∀ n, P.real (D (n + K)) ≤ (1 - p ^ K) * P.real (D n)) ∧
    P (⋂ n, D n) = 0 := by
  have hbPast (n j) : Past (n + j) (runBlock D good n j) := by
    induction j with
    | zero => exact hD n
    | succ j ih => exact past_inter (past_mono (Nat.le_succ _) ih) (hG _)
  have hprob (n j) : p ^ j * P.real (D n) ≤ P.real (runBlock D good n j) := by
    induction j with
    | zero => simp [runBlock]
    | succ j ih =>
      have h := (mul_le_mul_of_nonneg_left ih hp.le).trans (hchance _ _ (hbPast n j))
      simpa only [pow_succ', mul_assoc, runBlock] using h
  have hsub (n j) : runBlock D good n j ⊆ D n := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => exact inter_subset_left.trans ih
  have hrem (n j) : ∀ᵐ z ∂P, z ∈ runBlock D good n j → r (n + j) z ≤ K - j := by
    induction j with
    | zero => exact hbound n
    | succ j ih =>
      filter_upwards [ih, hdrop (n + j)] with z hz hg hmem
      obtain ⟨hl, hr⟩ := hmem
      have h1 := hz hl
      have h2 := hg hr
      change r (n + j + 1) z ≤ K - (j + 1)
      omega
  have hblock (n) : P.real (D (n + K)) ≤ (1 - p ^ K) * P.real (D n) := by
    have hnull : AEDisjoint P (D (n + K)) (runBlock D good n K) := by
      have hh : ∀ᵐ z ∂P, z ∉ D (n + K) ∩ runBlock D good n K := by
        filter_upwards [hrem n K] with z hz hbad
        have h1 := hz hbad.2
        have h2 := hpos _ _ hbad.1
        omega
      simpa [AEDisjoint] using ae_iff.mp hh
    have hle : P.real (D (n + K) ∪ runBlock D good n K) ≤ P.real (D n) :=
      measureReal_mono (union_subset (hanti (Nat.le_add_right n K)) (hsub n K))
    rw [measureReal_union₀ (past_meas (hbPast n K)).nullMeasurableSet hnull] at hle
    linarith only [hle, hprob n K]
  refine ⟨hblock, ?_⟩
  have h0 : 0 ≤ 1 - p ^ K := sub_nonneg.mpr (pow_le_one₀ hp.le hp1)
  have hlt : 1 - p ^ K < 1 := sub_lt_self _ (pow_pos hp _)
  have hbound' (j : ℕ) : P.real (D (j * K)) ≤ (1 - p ^ K) ^ j * P.real (D 0) := by
    induction j with
    | zero => simp
    | succ j ih => simpa only [Nat.succ_mul, pow_succ', mul_assoc] using
        (hblock (j * K)).trans (mul_le_mul_of_nonneg_left ih h0)
  have hfinal (j : ℕ) : P.real (⋂ n, D n) ≤ (1 - p ^ K) ^ j * P.real (D 0) :=
    (measureReal_mono (iInter_subset D (j * K))).trans (hbound' j)
  have ht : Tendsto (fun j : ℕ => (1 - p ^ K) ^ j * P.real (D 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).mul_const (P.real (D 0))
  have hz : P.real (⋂ n, D n) = 0 := le_antisymm (ge_of_tendsto' ht hfinal) measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _)

end MeasureTheory.FiniteHistoryBlocks
