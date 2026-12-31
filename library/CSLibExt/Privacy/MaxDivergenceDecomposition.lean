/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Privacy.ApproximateDifferentialPrivacy
public import MathlibExt.Probability.MarkovChainContraction
public import MathlibExt.Probability.CappedSourceVariationRadius
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.MulticommodityFlow

/-!
# Approximate max-divergence decomposition (finite discrete)

Parts 1 and 2 of Dwork and Roth, Section 3.5.1, Lemma 3.17, over a
finite outcome type. Part 1: an approximate max-divergence bound
yields a repaired distribution `P~` within total variation `δ` of
`P` with pure max-divergence `D∞ (P~‖Q) ≤ ε`. Part 2: the two
approximate bounds together hold exactly when two witnesses `P'`,
`Q'` within `δ / (exp ε + 1)` of `P`, `Q` satisfy the pure bound in
both directions (`approxMaxDivLE_both_iff_exists_repair`).

Finite outcome scope: `[Fintype Outcome] [Nonempty Outcome]`. Total
variation is the shared `MarkovChainContraction.tvDist`. The finite
`Finset`-sum predicates below are connected to the
`IsApproxDP`/`toOuterMeasure` form by bridge theorems in both
directions.
-/

@[expose] public section

namespace CSLibExt.Privacy.MaxDivergenceDecomposition

open MathlibExt.Probability.MarkovChainContraction
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

/-- Finite approximate max-divergence bound. -/
def approxMaxDivLE {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps delta : ℝ) : Prop :=
  ∀ s : Finset Outcome,
    ∑ w ∈ s, (P w).toReal ≤ Real.exp eps * ∑ w ∈ s, (Q w).toReal + delta

/-- Finite pure max-divergence bound. -/
def maxDivLE {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) : Prop :=
  ∀ w, (P w).toReal ≤ Real.exp eps * (Q w).toReal

/-- Unfolding of the shared total variation distance on `toReal` masses. -/
private theorem tvDist_unfold {Outcome : Type*} [Fintype Outcome] (P R : PMF Outcome) :
    tvDist P R = (1 / 2) * ∑ w, |(P w).toReal - (R w).toReal| :=
  rfl

/-- On a finite type, nonnegative real masses with sum one are the real masses of a `PMF`. -/
private theorem exists_pmf_toReal_eq {Outcome : Type*} [Fintype Outcome] {f : Outcome → ℝ}
    (hf : ∀ w, 0 ≤ f w) (hsum : ∑ w, f w = 1) : ∃ p : PMF Outcome, ∀ w, (p w).toReal = f w :=
  ⟨PMF.ofFintype (fun w => ENNReal.ofReal (f w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hf w, hsum, ENNReal.ofReal_one]),
    fun w => ENNReal.toReal_ofReal (hf w)⟩

open Classical in
/-- Outcomes where `P` exceeds the `exp eps`-scaled `Q` mass. -/
noncomputable def excessSet {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) : Finset Outcome :=
  Finset.univ.filter (fun w => Real.exp eps * (Q w).toReal < (P w).toReal)

open Classical in
/-- Total excess mass of `P` over the scaled `Q` on `excessSet`. -/
noncomputable def excessMass {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) : ℝ :=
  ∑ w ∈ excessSet P Q eps, ((P w).toReal - Real.exp eps * (Q w).toReal)

/-- Pointwise capped envelope. -/
noncomputable def capEnvelope {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) : ℝ :=
  min ((P w).toReal) (Real.exp eps * (Q w).toReal)

open Classical in
theorem mem_excessSet {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) :
    w ∈ excessSet P Q eps ↔ Real.exp eps * (Q w).toReal < (P w).toReal := by
  simp [excessSet]

open Classical in
theorem excessMass_nonneg {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) : 0 ≤ excessMass P Q eps := by
  apply Finset.sum_nonneg
  intro w hw
  rw [mem_excessSet] at hw
  linarith

theorem capEnvelope_le_left {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) :
    capEnvelope P Q eps w ≤ (P w).toReal :=
  min_le_left _ _

theorem capEnvelope_nonneg {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) :
    0 ≤ capEnvelope P Q eps w := by
  apply le_min
  · exact ENNReal.toReal_nonneg
  · apply mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

open Classical in
theorem capEnvelope_eq_left_of_not_mem {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome)
    (hw : w ∉ excessSet P Q eps) :
    capEnvelope P Q eps w = (P w).toReal := by
  have hle : (P w).toReal ≤ Real.exp eps * (Q w).toReal := by
    have h := mt (mem_excessSet P Q eps w).mpr hw
    exact le_of_not_gt h
  simp [capEnvelope, min_eq_left hle]

open Classical in
theorem capEnvelope_eq_right_of_mem {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome)
    (hw : w ∈ excessSet P Q eps) :
    capEnvelope P Q eps w = Real.exp eps * (Q w).toReal := by
  have hlt : Real.exp eps * (Q w).toReal < (P w).toReal :=
    (mem_excessSet P Q eps w).mp hw
  simp [capEnvelope, min_eq_right (le_of_lt hlt)]

open Classical in
theorem sum_capEnvelope {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) :
    ∑ w, capEnvelope P Q eps w = 1 - excessMass P Q eps := by
  have h (w : Outcome) : capEnvelope P Q eps w = (P w).toReal -
      if Real.exp eps * (Q w).toReal < (P w).toReal then
        (P w).toReal - Real.exp eps * (Q w).toReal else 0 := by
    unfold capEnvelope
    split_ifs with h
    · rw [min_eq_right h.le, sub_sub_cancel]
    · rw [min_eq_left (not_lt.mp h), sub_zero]
  rw [Finset.sum_congr rfl fun w _ => h w, Finset.sum_sub_distrib, sum_toReal_eq_one,
    ← Finset.sum_filter]
  rfl

open Classical in
theorem excessMass_le_delta {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps delta : ℝ)
    (h : approxMaxDivLE P Q eps delta) :
    excessMass P Q eps ≤ delta := by
  rw [excessMass, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [h (excessSet P Q eps)]

open Classical in
theorem sum_cq_minus_cap {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) :
    ∑ w, (Real.exp eps * (Q w).toReal - capEnvelope P Q eps w) =
      Real.exp eps - 1 + excessMass P Q eps := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal_eq_one, sum_capEnvelope]
  ring

open Classical in
/-- Mixing coefficient for the repaired distribution. -/
noncomputable def repairCoeff {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) : ℝ :=
  excessMass P Q eps / (Real.exp eps - 1 + excessMass P Q eps)

open Classical in
theorem repairCoeff_denom_pos {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) :
    0 < Real.exp eps - 1 + excessMass P Q eps := by
  have hc : (1 : ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  linarith

open Classical in
theorem repairCoeff_nonneg {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) :
    0 ≤ repairCoeff P Q eps := by
  apply div_nonneg (le_of_lt hd)
  exact le_of_lt (repairCoeff_denom_pos P Q eps heps hd)

open Classical in
theorem repairCoeff_le_one {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) :
    repairCoeff P Q eps ≤ 1 := by
  have hc : (1 : ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  have hpos := repairCoeff_denom_pos P Q eps heps hd
  simp only [repairCoeff]
  rw [div_le_one hpos]
  linarith

open Classical in
theorem repairCoeff_mul_denom {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) :
    repairCoeff P Q eps * (Real.exp eps - 1 + excessMass P Q eps) =
      excessMass P Q eps := by
  simp only [repairCoeff]
  have hne : Real.exp eps - 1 + excessMass P Q eps ≠ 0 :=
    ne_of_gt (repairCoeff_denom_pos P Q eps heps hd)
  rw [div_mul_cancel₀ _ hne]

/-- Repaired pointwise masses: the clip-and-refill vector
`MathlibExt.Probability.CappedSourceVariationRadius.refill` of the real masses of `P` against
the caps `exp eps * Q`. -/
noncomputable def repairFun {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) : ℝ :=
  MathlibExt.Probability.CappedSourceVariationRadius.refill (fun w => (P w).toReal)
    (fun w => Real.exp eps * (Q w).toReal) w

open Classical in
/-- The shared refill, written with this file's envelope and mixing coefficient. -/
private theorem repairFun_eq {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) :
    repairFun P Q eps w = capEnvelope P Q eps w + repairCoeff P Q eps *
      (Real.exp eps * (Q w).toReal - capEnvelope P Q eps w) := by
  have gap (v : Outcome) : max (Real.exp eps * (Q v).toReal - (P v).toReal) 0 =
      Real.exp eps * (Q v).toReal - capEnvelope P Q eps v := by
    simp only [capEnvelope]
    rcases le_total ((P v).toReal) (Real.exp eps * (Q v).toReal) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have exc : MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv (fun w => (P w).toReal)
      (fun w => Real.exp eps * (Q w).toReal) = excessMass P Q eps := by
    simp only [MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv, excessMass,
      excessSet, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro v _
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have slack : MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv
      (fun w => Real.exp eps * (Q w).toReal) (fun w => (P w).toReal) =
      Real.exp eps - 1 + excessMass P Q eps := by
    simp only [MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv, gap]
    exact sum_cq_minus_cap P Q eps
  simp only [repairFun, MathlibExt.Probability.CappedSourceVariationRadius.refill, exc, slack,
    gap, repairCoeff]
  rfl

open Classical in
theorem repairFun_ge_cap {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) (w : Outcome) :
    capEnvelope P Q eps w ≤ repairFun P Q eps w := by
  simp only [repairFun_eq]
  have ht := repairCoeff_nonneg P Q eps heps hd
  have hgap : 0 ≤ Real.exp eps * (Q w).toReal - capEnvelope P Q eps w :=
    sub_nonneg.mpr (min_le_right _ _)
  linarith [mul_nonneg ht hgap]

open Classical in
theorem repairFun_le_cq {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) (w : Outcome) :
    repairFun P Q eps w ≤ Real.exp eps * (Q w).toReal := by
  simp only [repairFun_eq]
  have ht0 := repairCoeff_nonneg P Q eps heps hd
  have ht1 := repairCoeff_le_one P Q eps heps hd
  have hgap : 0 ≤ Real.exp eps * (Q w).toReal - capEnvelope P Q eps w :=
    sub_nonneg.mpr (min_le_right _ _)
  have hmul : repairCoeff P Q eps *
      (Real.exp eps * (Q w).toReal - capEnvelope P Q eps w) ≤
      Real.exp eps * (Q w).toReal - capEnvelope P Q eps w := by
    have := mul_le_mul_of_nonneg_right ht1 hgap
    simpa using this
  linarith

open Classical in
theorem repairFun_nonneg {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) (w : Outcome) :
    0 ≤ repairFun P Q eps w := by
  exact le_trans (capEnvelope_nonneg P Q eps w)
    (repairFun_ge_cap P Q eps heps hd w)

open Classical in
theorem sum_repairFun {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) :
    ∑ w, repairFun P Q eps w = 1 := by
  classical
  have hsumCap := sum_capEnvelope P Q eps
  have hgap := sum_cq_minus_cap P Q eps
  have hcoeff := repairCoeff_mul_denom P Q eps heps hd
  have h1 : ∑ w, repairFun P Q eps w =
      (∑ w, capEnvelope P Q eps w) + repairCoeff P Q eps *
        ∑ w, (Real.exp eps * (Q w).toReal - capEnvelope P Q eps w) := by
    simp only [repairFun_eq, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h1, hsumCap, hgap, hcoeff]
  ring

open Classical in
/-- Repaired distribution: `P` when excess is zero, else the envelope mixture. -/
noncomputable def repairPMF {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps) : PMF Outcome :=
  if hd : excessMass P Q eps = 0 then P
  else
    have hpos : 0 < excessMass P Q eps :=
      lt_of_le_of_ne (excessMass_nonneg P Q eps) (Ne.symm hd)
    PMF.ofFintype (fun w => ENNReal.ofReal (repairFun P Q eps w)) (by
      have hsum := sum_repairFun P Q eps heps hpos
      have hnn : ∀ i, i ∈ Finset.univ → 0 ≤ repairFun P Q eps i :=
        fun i _ => repairFun_nonneg P Q eps heps hpos i
      have hof := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (f := fun w => repairFun P Q eps w) hnn
      rw [hsum, ENNReal.ofReal_one] at hof
      exact hof.symm)

open Classical in
theorem repairPMF_apply_of_pos {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) (w : Outcome) :
    ((repairPMF P Q eps heps w).toReal) = repairFun P Q eps w := by
  have hne : excessMass P Q eps ≠ 0 := ne_of_gt hd
  simp only [repairPMF, hne, dite_false]
  rw [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (repairFun_nonneg P Q eps heps hd w)

open Classical in
theorem repairPMF_maxDivLE_of_pos {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (hd : 0 < excessMass P Q eps) :
    maxDivLE (repairPMF P Q eps heps) Q eps := by
  intro w
  rw [repairPMF_apply_of_pos P Q eps heps hd w]
  exact repairFun_le_cq P Q eps heps hd w

open Classical in
theorem repairPMF_tvDist_le_of_pos {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ) (heps : 0 ≤ eps)
    (h : approxMaxDivLE P Q eps delta)
    (hd : 0 < excessMass P Q eps) :
    tvDist P (repairPMF P Q eps heps) ≤ delta := by
  classical
  have hover : ∑ w, capEnvelope P Q eps w ≤
      ∑ w, min ((P w).toReal) (((repairPMF P Q eps heps) w).toReal) := by
    apply Finset.sum_le_sum
    intro w _
    apply le_min
    · exact capEnvelope_le_left P Q eps w
    · rw [repairPMF_apply_of_pos P Q eps heps hd w]
      exact repairFun_ge_cap P Q eps heps hd w
  have htv := MathlibExt.Probability.FiniteStatisticalDistance.sum_min_eq_one_sub_tvDist
    (sum_toReal_eq_one P) (sum_toReal_eq_one (repairPMF P Q eps heps))
  have hcap := sum_capEnvelope P Q eps
  have hdle := excessMass_le_delta P Q eps delta h
  unfold tvDist
  linarith

open Classical in
theorem maxDivLE_of_excess_eq_zero {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ)
    (hd : excessMass P Q eps = 0) :
    maxDivLE P Q eps := by
  intro w
  by_contra h
  refine (Finset.sum_pos (fun v hv => ?_) ⟨w, (mem_excessSet P Q eps w).2 (not_le.1 h)⟩).ne' hd
  exact sub_pos.2 ((mem_excessSet P Q eps v).1 hv)

open Classical in
/-- Forward direction: an approximate bound yields a repaired distribution. -/
theorem exists_repair_of_approx {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (h : approxMaxDivLE P Q eps delta) :
    ∃ Ptilde, tvDist P Ptilde ≤ delta ∧ maxDivLE Ptilde Q eps := by
  classical
  by_cases hd : excessMass P Q eps = 0
  · refine ⟨P, ?_, maxDivLE_of_excess_eq_zero P Q eps hd⟩
    have h0 : tvDist P P = 0 :=
      MathlibExt.Probability.MarkovMixing.tvDist_self _
    rw [h0]
    exact hdelta
  · have hpos : 0 < excessMass P Q eps :=
      lt_of_le_of_ne (excessMass_nonneg P Q eps) (Ne.symm hd)
    exact ⟨repairPMF P Q eps heps,
      repairPMF_tvDist_le_of_pos P Q eps delta heps h hpos,
      repairPMF_maxDivLE_of_pos P Q eps heps hpos⟩

/-- On a finite outcome type, the mass of a finite event under `P` exceeds its mass under `R`
by at most the total variation distance. -/
private theorem event_diff_le_tvDist {Outcome : Type*} [Fintype Outcome]
    (P R : PMF Outcome) (s : Finset Outcome) :
    (∑ w ∈ s, (P w).toReal) - (∑ w ∈ s, (R w).toReal) ≤ tvDist P R := by
  rw [← Finset.sum_sub_distrib, tvDist, MathlibExt.Probability.MarkovMixing.tvDist_comm]
  exact MathlibExt.Probability.Flows.sum_sub_le_tvDist (sum_toReal_eq_one R)
    (sum_toReal_eq_one P) s

open Classical in
/-- Backward direction: a repaired witness implies the approximate bound. -/
theorem approx_of_exists_repair {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (Ptilde : PMF Outcome)
    (htv : tvDist P Ptilde ≤ delta)
    (hmax : maxDivLE Ptilde Q eps) :
    approxMaxDivLE P Q eps delta := by
  intro s
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ s) => hmax w
  rw [← Finset.mul_sum] at hsum
  linarith [event_diff_le_tvDist P Ptilde s]

/-- Zero-delta case: singleton events give a pure bound. -/
theorem maxDiv_of_approx_zero {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ)
    (h : approxMaxDivLE P Q eps 0) :
    maxDivLE P Q eps := by
  intro w
  have hsingle := h {w}
  simp only [Finset.sum_singleton] at hsingle
  linarith

open Classical in
theorem excess_eq_zero_of_approx_zero {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ)
    (h : approxMaxDivLE P Q eps 0) :
    excessMass P Q eps = 0 := by
  apply le_antisymm
  · exact excessMass_le_delta P Q eps 0 h
  · exact excessMass_nonneg P Q eps

/-- For `0 ≤ delta` and a finite event `s`, the bound `P(s) ≤ exp eps * Q(s) + delta` holds for
the outer measures of `P` and `Q` exactly when it holds for their sums of real masses. -/
private theorem toOuterMeasure_le_iff {Outcome : Type*} (P Q : PMF Outcome) (s : Finset Outcome)
    (eps : ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    P.toOuterMeasure ↑s ≤ ENNReal.ofReal (Real.exp eps) * Q.toOuterMeasure ↑s +
        ENNReal.ofReal delta ↔
      ∑ w ∈ s, (P w).toReal ≤ Real.exp eps * ∑ w ∈ s, (Q w).toReal + delta := by
  have h (R : PMF Outcome) :
      R.toOuterMeasure ↑s = ENNReal.ofReal (∑ w ∈ s, (R w).toReal) := by
    rw [PMF.toOuterMeasure_apply_finset,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_toReal (R.apply_ne_top a)).symm
  have hnn : 0 ≤ Real.exp eps * ∑ w ∈ s, (Q w).toReal :=
    mul_nonneg (Real.exp_pos eps).le (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [h, h, ← ENNReal.ofReal_mul (Real.exp_pos eps).le, ← ENNReal.ofReal_add hnn hdelta,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn hdelta)]

/-- Event privacy implies the finite approximate bound. -/
theorem approxMaxDivLE_of_isApproxDP {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome]
    {D : Type*} {M : D → PMF Outcome} {adj : D → D → Prop} {eps delta : ℝ}
    (h : CSLibExt.Privacy.DifferentialPrivacy.IsApproxDP M adj eps delta)
    {d d' : D} (hadj : adj d d') :
    approxMaxDivLE (M d) (M d') eps delta := fun s =>
  (toOuterMeasure_le_iff _ _ s eps h.2.1).1 (h.2.2 d d' hadj ↑s)

/-- The finite bound for all adjacent pairs gives event privacy. -/
theorem isApproxDP_of_forall_approxMaxDivLE {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome]
    {D : Type*} (M : D → PMF Outcome) (adj : D → D → Prop)
    {eps delta : ℝ} (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (h : ∀ d d', adj d d' → approxMaxDivLE (M d) (M d') eps delta) :
    CSLibExt.Privacy.DifferentialPrivacy.IsApproxDP M adj eps delta := by
  classical
  refine ⟨heps, hdelta, fun d d' hadj s => ?_⟩
  have hcoe : ↑(Finset.univ.filter (· ∈ s)) = s := by simp
  rw [← hcoe, toOuterMeasure_le_iff _ _ _ _ hdelta]
  exact h d d' hadj _

/-- Repair from event privacy directly. -/
theorem exists_repair_of_isApproxDP {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] {D : Type*} {M : D → PMF Outcome}
    {adj : D → D → Prop} {eps delta : ℝ}
    (h : CSLibExt.Privacy.DifferentialPrivacy.IsApproxDP M adj eps delta)
    {d d' : D} (hadj : adj d d') :
    ∃ Ptilde, tvDist (M d) Ptilde ≤ delta ∧ maxDivLE Ptilde (M d') eps :=
  exists_repair_of_approx (M d) (M d') eps delta h.1 h.2.1
    (approxMaxDivLE_of_isApproxDP h hadj)

/-
Part 2 of Dwork-Roth Lemma 3.17 (§3.5.1): simultaneous repair.

The book prints a one-directional pure bound in the conclusion, but the
iff with a one-directional pure bound is false (e.g. `ε = log 2`,
`δ = 0`, `P = (1, 0)`, `Q = (1/2, 1/2)` satisfies the one-directional
conclusion with zero movement while the reverse approximate bound
fails). The formal statement therefore requires `maxDivLE` in BOTH
directions for the SAME witnesses; this deviation is deliberate.
-/

/-- Balanced lower envelope: per-atom mean mass over `exp ε + 1`. -/
private noncomputable def repair2L {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) : ℝ :=
  ((P w).toReal + (Q w).toReal) / (Real.exp eps + 1)

/-- Balanced upper envelope: `exp ε` times the lower envelope. -/
private noncomputable def repair2U {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) : ℝ :=
  Real.exp eps * repair2L P Q eps w

/-- `P` masses clamped into the balanced interval. -/
private noncomputable def repair2R {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) : ℝ :=
  min (max ((P w).toReal) (repair2L P Q eps w)) (repair2U P Q eps w)

private theorem exp_add_one_pos (eps : ℝ) : (0:ℝ) < Real.exp eps + 1 := by
  linarith [Real.exp_pos eps]

private theorem repair2L_nonneg {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) :
    0 ≤ repair2L P Q eps w := by
  simp only [repair2L]
  exact div_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (le_of_lt (exp_add_one_pos eps))

private theorem repair2L_le_U {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (w : Outcome) :
    repair2L P Q eps w ≤ repair2U P Q eps w := by
  have h1 : (1:ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  have hL := repair2L_nonneg P Q eps w
  calc repair2L P Q eps w = 1 * repair2L P Q eps w := (one_mul _).symm
    _ ≤ Real.exp eps * repair2L P Q eps w :=
        mul_le_mul_of_nonneg_right h1 hL
    _ = repair2U P Q eps w := rfl

private theorem repair2R_ge_L {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (w : Outcome) :
    repair2L P Q eps w ≤ repair2R P Q eps w := by
  simp only [repair2R]
  exact le_min (le_max_right _ _) (repair2L_le_U P Q eps heps w)

private theorem repair2R_le_U {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome) :
    repair2R P Q eps w ≤ repair2U P Q eps w := by
  simp only [repair2R]
  exact min_le_right _ _

private theorem not_mem_excess_both {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (w : Outcome) (hPQ : w ∈ excessSet P Q eps)
    (hQP : w ∈ excessSet Q P eps) : False := by
  rw [mem_excessSet] at hPQ hQP
  have ha1 : (1:ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  linarith [le_mul_of_one_le_left (ENNReal.toReal_nonneg (a := P w)) ha1,
    le_mul_of_one_le_left (ENNReal.toReal_nonneg (a := Q w)) ha1]

private theorem repair2L_le_of_mem {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (w : Outcome) (hw : w ∈ excessSet P Q eps) :
    repair2L P Q eps w ≤ (P w).toReal := by
  have ha1 : (1:ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  have hc := exp_add_one_pos eps
  have hpnn : (0:ℝ) ≤ (P w).toReal := ENNReal.toReal_nonneg
  have hqnn : (0:ℝ) ≤ (Q w).toReal := ENNReal.toReal_nonneg
  rw [mem_excessSet] at hw
  have hqa : (Q w).toReal ≤ Real.exp eps * (P w).toReal :=
    le_trans (le_mul_of_one_le_left hqnn ha1)
      (le_trans (le_of_lt hw) (le_mul_of_one_le_left hpnn ha1))
  simp only [repair2L]
  rw [div_le_iff₀ hc]
  linarith [hqa]

private theorem repair2U_le_of_mem {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ)
    (w : Outcome) (hw : w ∈ excessSet P Q eps) :
    repair2U P Q eps w ≤ (P w).toReal := by
  have hc := exp_add_one_pos eps
  rw [mem_excessSet] at hw
  simp only [repair2U, repair2L, ← mul_div_assoc, div_le_iff₀ hc]
  linarith [le_of_lt hw]

private theorem repair2R_eq_U_of_mem {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (w : Outcome) (hw : w ∈ excessSet P Q eps) :
    repair2R P Q eps w = repair2U P Q eps w := by
  simp only [repair2R, max_eq_left (repair2L_le_of_mem P Q eps heps w hw),
    min_eq_right (repair2U_le_of_mem P Q eps w hw)]

private theorem repair2L_ge_of_mem_swap {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome)
    (hw : w ∈ excessSet Q P eps) :
    (P w).toReal ≤ repair2L P Q eps w := by
  have hc := exp_add_one_pos eps
  rw [mem_excessSet] at hw
  simp only [repair2L]
  rw [le_div_iff₀ hc]
  linarith [le_of_lt hw]

private theorem repair2R_eq_L_of_mem_swap {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (w : Outcome) (hw : w ∈ excessSet Q P eps) :
    repair2R P Q eps w = repair2L P Q eps w := by
  simp only [repair2R, max_eq_right (repair2L_ge_of_mem_swap P Q eps w hw),
    min_eq_left (repair2L_le_U P Q eps heps w)]

private theorem repair2R_eq_of_not_mem {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (w : Outcome)
    (hPQ : w ∉ excessSet P Q eps) (hQP : w ∉ excessSet Q P eps) :
    repair2R P Q eps w = (P w).toReal := by
  have hc := exp_add_one_pos eps
  have hle1 : (P w).toReal ≤ Real.exp eps * (Q w).toReal := by
    have h := mt (mem_excessSet P Q eps w).mpr hPQ
    exact le_of_not_gt h
  have hle2 : (Q w).toReal ≤ Real.exp eps * (P w).toReal := by
    have h := mt (mem_excessSet Q P eps w).mpr hQP
    exact le_of_not_gt h
  have hLp : repair2L P Q eps w ≤ (P w).toReal := by
    simp only [repair2L]
    rw [div_le_iff₀ hc]
    linarith [hle2]
  have hUp : (P w).toReal ≤ repair2U P Q eps w := by
    simp only [repair2U, repair2L, ← mul_div_assoc, le_div_iff₀ hc]
    linarith [hle1]
  simp only [repair2R, max_eq_left hLp, min_eq_left hUp]

/-- Over a finite nonempty outcome type, for `0 ≤ eps`, a sum over all outcomes
whose summand `g` vanishes off
`excessSet P Q eps ∪ excessSet Q P eps`, equals
`c₁ * ((P w).toReal - exp eps * (Q w).toReal) / (exp eps + 1)` on
`excessSet P Q eps` and `c₂ * ((Q w).toReal - exp eps * (P w).toReal) / (exp eps + 1)`
on `excessSet Q P eps`, is `(c₁ * excessMass P Q eps + c₂ * excessMass Q P eps) /
(exp eps + 1)`. -/
private theorem sum_eq_of_excessSet {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps)
    (g : Outcome → ℝ) (c₁ c₂ : ℝ)
    (hvan : ∀ w, w ∉ excessSet P Q eps → w ∉ excessSet Q P eps → g w = 0)
    (hP : ∀ w ∈ excessSet P Q eps, g w =
      c₁ * ((P w).toReal - Real.exp eps * (Q w).toReal) / (Real.exp eps + 1))
    (hQ : ∀ w ∈ excessSet Q P eps, g w =
      c₂ * ((Q w).toReal - Real.exp eps * (P w).toReal) / (Real.exp eps + 1)) :
    ∑ w, g w =
      (c₁ * excessMass P Q eps + c₂ * excessMass Q P eps) / (Real.exp eps + 1) := by
  classical
  have hdisj : Disjoint (excessSet P Q eps) (excessSet Q P eps) :=
    Finset.disjoint_left.mpr (fun w hPQ hQP =>
      not_mem_excess_both P Q eps heps w hPQ hQP)
  have hvan' : ∀ w ∈ (Finset.univ : Finset Outcome),
      w ∉ excessSet P Q eps ∪ excessSet Q P eps → g w = 0 := by
    intro w _ hw
    rw [Finset.mem_union, not_or] at hw
    exact hvan w hw.1 hw.2
  rw [← Finset.sum_subset (Finset.subset_univ _) hvan', Finset.sum_union hdisj,
    Finset.sum_congr rfl hP, Finset.sum_congr rfl hQ, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, add_div]
  simp only [excessMass]

private theorem sum_repair2R_sub {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps) :
    (∑ w, repair2R P Q eps w) - 1 =
      (excessMass Q P eps - excessMass P Q eps) / (Real.exp eps + 1) := by
  have hc0 : Real.exp eps + 1 ≠ 0 := ne_of_gt (exp_add_one_pos eps)
  have hvan : ∀ w, w ∉ excessSet P Q eps → w ∉ excessSet Q P eps →
      repair2R P Q eps w - (P w).toReal = 0 := by
    intro w hPQ hQP
    rw [repair2R_eq_of_not_mem P Q eps w hPQ hQP, sub_self]
  have hP : ∀ w ∈ excessSet P Q eps,
      repair2R P Q eps w - (P w).toReal =
        (-1) * ((P w).toReal - Real.exp eps * (Q w).toReal) / (Real.exp eps + 1) := by
    intro w hw
    rw [repair2R_eq_U_of_mem P Q eps heps w hw]
    simp only [repair2U, repair2L]
    field_simp
    ring
  have hQ : ∀ w ∈ excessSet Q P eps,
      repair2R P Q eps w - (P w).toReal =
        1 * ((Q w).toReal - Real.exp eps * (P w).toReal) / (Real.exp eps + 1) := by
    intro w hw
    rw [repair2R_eq_L_of_mem_swap P Q eps heps w hw]
    simp only [repair2L]
    field_simp
    ring
  have htot := sum_eq_of_excessSet P Q eps heps
    (fun w => repair2R P Q eps w - (P w).toReal) (-1) 1 hvan hP hQ
  rw [Finset.sum_sub_distrib, sum_toReal_eq_one P] at htot
  rw [htot]
  ring

private theorem sum_abs_sub_repair2R {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) (heps : 0 ≤ eps) :
    ∑ w, |(P w).toReal - repair2R P Q eps w| =
      (excessMass P Q eps + excessMass Q P eps) / (Real.exp eps + 1) := by
  have hc0 : Real.exp eps + 1 ≠ 0 := ne_of_gt (exp_add_one_pos eps)
  have hvan : ∀ w, w ∉ excessSet P Q eps → w ∉ excessSet Q P eps →
      |(P w).toReal - repair2R P Q eps w| = 0 := by
    intro w hPQ hQP
    rw [repair2R_eq_of_not_mem P Q eps w hPQ hQP, sub_self, abs_zero]
  have hP : ∀ w ∈ excessSet P Q eps,
      |(P w).toReal - repair2R P Q eps w| =
        1 * ((P w).toReal - Real.exp eps * (Q w).toReal) / (Real.exp eps + 1) := by
    intro w hw
    rw [repair2R_eq_U_of_mem P Q eps heps w hw,
      abs_of_nonneg (sub_nonneg.mpr (repair2U_le_of_mem P Q eps w hw))]
    simp only [repair2U, repair2L]
    field_simp
    ring
  have hQ : ∀ w ∈ excessSet Q P eps,
      |(P w).toReal - repair2R P Q eps w| =
        1 * ((Q w).toReal - Real.exp eps * (P w).toReal) / (Real.exp eps + 1) := by
    intro w hw
    rw [repair2R_eq_L_of_mem_swap P Q eps heps w hw,
      abs_of_nonpos (sub_nonpos.mpr (repair2L_ge_of_mem_swap P Q eps w hw))]
    simp only [repair2L]
    field_simp
    ring
  rw [sum_eq_of_excessSet P Q eps heps
    (fun w => |(P w).toReal - repair2R P Q eps w|) 1 1 hvan hP hQ]
  ring

private theorem sum_repair2L {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) :
    ∑ w, repair2L P Q eps w = 2 / (Real.exp eps + 1) := by
  simp only [repair2L]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_toReal_eq_one, sum_toReal_eq_one,
    one_add_one_eq_two]

private theorem sum_repair2U {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps : ℝ) :
    ∑ w, repair2U P Q eps w = Real.exp eps * (2 / (Real.exp eps + 1)) := by
  simp only [repair2U, ← Finset.mul_sum, sum_repair2L]

private theorem exists_interp_sum_one {Outcome : Type*} [Fintype Outcome]
    (lo hi r : Outcome → ℝ)
    (hlo : ∀ w, lo w ≤ r w) (hhi : ∀ w, r w ≤ hi w)
    (hlo_sum : ∑ w, lo w ≤ 1) (hhi_sum : 1 ≤ ∑ w, hi w) :
    ∃ r' : Outcome → ℝ, (∀ w, lo w ≤ r' w) ∧ (∀ w, r' w ≤ hi w) ∧
      (∑ w, r' w = 1) ∧ (∑ w, |r w - r' w| = |1 - ∑ w, r w|) := by
  have between (a b : Outcome → ℝ) (hab : a ≤ b)
      (ha : ∑ w, a w ≤ 1) (hb : 1 ≤ ∑ w, b w) :
      ∃ x ∈ Set.Icc a b, ∑ w, x w = 1 := by
    have hsum : Continuous (fun x : Outcome → ℝ => ∑ w, x w) :=
      continuous_finsetSum _ fun w _ => continuous_apply w
    exact (convex_Icc a b).isPreconnected.intermediate_value
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hsum.continuousOn ⟨ha, hb⟩
  -- Use `r` as one endpoint so that all coordinate changes have the same sign.
  rcases le_total (∑ w, r w) 1 with hr | hr
  · obtain ⟨x, ⟨hrx, hxh⟩, hx⟩ := between r hi hhi hr hhi_sum
    refine ⟨x, fun w => (hlo w).trans (hrx w), hxh, hx, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hr), ← hx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hrx w))]
  · obtain ⟨x, ⟨hlx, hxr⟩, hx⟩ := between lo r hlo hlo_sum hr
    refine ⟨x, hlx, fun w => (hxr w).trans (hhi w), hx, ?_⟩
    rw [abs_sub_comm 1, abs_of_nonneg (sub_nonneg.mpr hr), ← hx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => abs_of_nonneg (sub_nonneg.mpr (hxr w))

private theorem approx_of_repair_pair {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (P' Q' : PMF Outcome)
    (htvP : tvDist P P' ≤ delta / (Real.exp eps + 1))
    (htvQ : tvDist Q Q' ≤ delta / (Real.exp eps + 1))
    (hmax : maxDivLE P' Q' eps) :
    approxMaxDivLE P Q eps delta := by
  intro s
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ s) => hmax w
  rw [← Finset.mul_sum] at hsum
  have hP := event_diff_le_tvDist P P' s
  have hQ := (event_diff_le_tvDist Q' Q s).trans
    ((MathlibExt.Probability.MarkovMixing.tvDist_comm _ _).trans_le htvQ)
  have hQ' := mul_le_mul_of_nonneg_left hQ (Real.exp_pos eps).le
  have hbase : Real.exp eps * (delta / (Real.exp eps + 1)) + delta / (Real.exp eps + 1) =
      delta := by
    field_simp
  linarith

private theorem approx_both_of_exists_repair_both {Outcome : Type*}
    [Fintype Outcome] [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (P' Q' : PMF Outcome)
    (htvP : tvDist P P' ≤ delta / (Real.exp eps + 1))
    (htvQ : tvDist Q Q' ≤ delta / (Real.exp eps + 1))
    (hmaxPQ : maxDivLE P' Q' eps) (hmaxQP : maxDivLE Q' P' eps) :
    approxMaxDivLE P Q eps delta ∧ approxMaxDivLE Q P eps delta :=
  ⟨approx_of_repair_pair P Q eps delta P' Q' htvP htvQ hmaxPQ,
    approx_of_repair_pair Q P eps delta Q' P' htvQ htvP hmaxQP⟩

private theorem exists_repair_both_of_approx_both {Outcome : Type*}
    [Fintype Outcome] [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (heps : 0 ≤ eps) (_hdelta : 0 ≤ delta)
    (hPQ : approxMaxDivLE P Q eps delta)
    (hQP : approxMaxDivLE Q P eps delta) :
    ∃ P' Q' : PMF Outcome, tvDist P P' ≤ delta / (Real.exp eps + 1) ∧
      tvDist Q Q' ≤ delta / (Real.exp eps + 1) ∧
      maxDivLE P' Q' eps ∧ maxDivLE Q' P' eps := by
  have ha1 : (1:ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  have hc := exp_add_one_pos eps
  have hLU (w : Outcome) :
      repair2L P Q eps w + repair2U P Q eps w = (P w).toReal + (Q w).toReal := by
    simp only [repair2U, repair2L]
    field_simp
    ring
  obtain ⟨r', hlo, hhi, hsum1, hmove⟩ := exists_interp_sum_one
    (repair2L P Q eps) (repair2U P Q eps) (repair2R P Q eps)
    (repair2R_ge_L P Q eps heps) (repair2R_le_U P Q eps)
    (by rw [sum_repair2L, div_le_one hc]; linarith)
    (by rw [sum_repair2U, ← mul_div_assoc, one_le_div hc]; linarith)
  obtain ⟨P', hP'⟩ := exists_pmf_toReal_eq
    (fun w => (repair2L_nonneg P Q eps w).trans (hlo w)) hsum1
  obtain ⟨Q', hQ'⟩ := exists_pmf_toReal_eq (f := fun w => (P w).toReal + (Q w).toReal - r' w)
    (fun w => by linarith [repair2L_nonneg P Q eps w, hLU w, hhi w])
    (by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal_eq_one,
      sum_toReal_eq_one, hsum1]; norm_num)
  have hTV : (1/2) * ∑ w, |(P w).toReal - r' w| ≤ delta / (Real.exp eps + 1) := by
    have htri := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
      abs_sub_le (P w).toReal (repair2R P Q eps w) (r' w)
    rw [Finset.sum_add_distrib, sum_abs_sub_repair2R P Q eps heps, hmove, abs_sub_comm,
      sum_repair2R_sub P Q eps heps, abs_div, abs_of_pos hc, ← add_div, le_div_iff₀ hc] at htri
    rw [le_div_iff₀ hc]
    have hA := excessMass_le_delta P Q eps delta hPQ
    have hB := excessMass_le_delta Q P eps delta hQP
    cases abs_cases (excessMass Q P eps - excessMass P Q eps) <;> linarith
  refine ⟨P', Q', ?_, ?_, fun w => ?_, fun w => ?_⟩
  · simpa only [tvDist_unfold, hP'] using hTV
  · have h (w : Outcome) : |(Q w).toReal - ((P w).toReal + (Q w).toReal - r' w)| =
        |(P w).toReal - r' w| := by rw [← abs_neg]; ring_nf
    simpa only [tvDist_unfold, hQ', h] using hTV
  · rw [hP', hQ']
    refine (hhi w).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos eps).le)
    linarith [hLU w, hhi w]
  · rw [hP', hQ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlo w) (Real.exp_pos eps).le)
    change _ ≤ repair2U P Q eps w
    linarith [hLU w, hlo w]

/-- Simultaneous repair iff: both approximate bounds hold exactly when two
witnesses within `δ / (exp ε + 1)` satisfy the pure bound in both
directions. The two-sided pure bound (rather than the book's
one-directional conclusion) is required for the reverse direction. -/
theorem approxMaxDivLE_both_iff_exists_repair {Outcome : Type*}
    [Fintype Outcome] [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (heps : 0 ≤ eps) (hdelta : 0 ≤ delta) :
    (approxMaxDivLE P Q eps delta ∧ approxMaxDivLE Q P eps delta) ↔
      ∃ P' Q' : PMF Outcome, tvDist P P' ≤ delta / (Real.exp eps + 1) ∧
        tvDist Q Q' ≤ delta / (Real.exp eps + 1) ∧
        maxDivLE P' Q' eps ∧ maxDivLE Q' P' eps := by
  constructor
  · rintro ⟨hPQ, hQP⟩
    exact exists_repair_both_of_approx_both P Q eps delta heps hdelta hPQ hQP
  · rintro ⟨P', Q', htvP, htvQ, hmaxPQ, hmaxQP⟩
    exact approx_both_of_exists_repair_both P Q eps delta P' Q' htvP htvQ
      hmaxPQ hmaxQP

private theorem min_le_mul_min_of_one_le (p q a : ℝ) (ha1 : 1 ≤ a)
    (hapos : 0 < a) (hp : 0 ≤ p) :
    min p (a * q) ≤ a * min q (a * p) := by
  rw [mul_min_of_nonneg _ _ hapos.le]
  exact le_min (min_le_right _ _) ((min_le_left _ _).trans ((le_mul_of_one_le_left hp ha1).trans
    (le_mul_of_one_le_left (mul_nonneg hapos.le hp) ha1)))

private theorem exists_dominated_of_common {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q : PMF Outcome) (eps delta : ℝ)
    (f g : Outcome → ℝ) (t : ℝ)
    (hf_nonneg : ∀ w, 0 ≤ f w) (hg_nonneg : ∀ w, 0 ≤ g w)
    (hf_sum : ∑ w, f w = t) (hg_sum : ∑ w, g w = t)
    (ht_le : 1 - delta ≤ t) (ht_pos : 0 < t)
    (hfg : ∀ w, f w ≤ Real.exp eps * g w)
    (hgf : ∀ w, g w ≤ Real.exp eps * f w)
    (hf_le : ∀ w, f w ≤ (P w).toReal)
    (hg_le : ∀ w, g w ≤ (Q w).toReal) :
    ∃ P₀ Q₀ : PMF Outcome,
      maxDivLE P₀ Q₀ eps ∧ maxDivLE Q₀ P₀ eps ∧
      (∀ w, (1 - delta) * (P₀ w).toReal ≤ (P w).toReal) ∧
      (∀ w, (1 - delta) * (Q₀ w).toReal ≤ (Q w).toReal) := by
  have hpmf {h : Outcome → ℝ} (h0 : ∀ w, 0 ≤ h w) (hsum : ∑ w, h w = t) :
      ∃ p : PMF Outcome, ∀ w, (p w).toReal = h w / t :=
    exists_pmf_toReal_eq (fun w => div_nonneg (h0 w) ht_pos.le)
      (by rw [← Finset.sum_div, hsum, div_self ht_pos.ne'])
  have hdom {h : Outcome → ℝ} (h0 : ∀ w, 0 ≤ h w) (w : Outcome) :
      (1 - delta) * (h w / t) ≤ h w :=
    (mul_le_mul_of_nonneg_right ht_le (div_nonneg (h0 w) ht_pos.le)).trans_eq
      (mul_div_cancel₀ _ ht_pos.ne')
  obtain ⟨P₀, hP₀⟩ := hpmf hf_nonneg hf_sum
  obtain ⟨Q₀, hQ₀⟩ := hpmf hg_nonneg hg_sum
  refine ⟨P₀, Q₀, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [hP₀, hQ₀, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hfg w) ht_pos.le
  · rw [hP₀, hQ₀, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hgf w) ht_pos.le
  · exact hP₀ w ▸ (hdom hf_nonneg w).trans (hf_le w)
  · exact hQ₀ w ▸ (hdom hg_nonneg w).trans (hg_le w)

/-- Over a finite outcome type, given `1 ≤ a` and nonnegative `u v : Outcome → ℝ`
with `∑ u < ∑ v`, `u w / a ≤ v w` and `v w ≤ a * u w` for every `w`, there is a
nonnegative `g` with `∑ g = ∑ u`, `g ≤ v`, `u ≤ a * g` and `g ≤ a * u` pointwise;
namely the convex combination `α * (u / a) + β * v` whose weights put `∑ u`
between `(∑ u) / a` and `∑ v`. -/
private theorem exists_shrunk_partner {Outcome : Type*} [Fintype Outcome]
    (u v : Outcome → ℝ) (a : ℝ) (ha1 : 1 ≤ a)
    (hu : ∀ w, 0 ≤ u w) (hv : ∀ w, 0 ≤ v w)
    (hlt : ∑ w, u w < ∑ w, v w)
    (hua_le_v : ∀ w, u w / a ≤ v w) (hv_le_au : ∀ w, v w ≤ a * u w) :
    ∃ g : Outcome → ℝ, (∀ w, 0 ≤ g w) ∧ ∑ w, g w = ∑ w, u w ∧
      (∀ w, g w ≤ v w) ∧ (∀ w, u w ≤ a * g w) ∧ (∀ w, g w ≤ a * u w) := by
  have hapos : (0:ℝ) < a := lt_of_lt_of_le zero_lt_one ha1
  have hva : (∑ w, u w) / a ≤ ∑ w, u w := by
    rw [div_le_iff₀ hapos]
    exact le_mul_of_one_le_right (Finset.sum_nonneg (fun w _ => hu w)) ha1
  obtain ⟨α, β, hα, hβ, hαβ, hmix⟩ :=
    (Convex.mem_Icc (hva.trans hlt.le)).mp ⟨hva, hlt.le⟩
  have hg_ge : ∀ w, u w / a ≤ α * (u w / a) + β * v w := fun w =>
    calc u w / a = α * (u w / a) + β * (u w / a) := by rw [← add_mul, hαβ, one_mul]
      _ ≤ α * (u w / a) + β * v w :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hua_le_v w) hβ) _
  have hg_le : ∀ w, α * (u w / a) + β * v w ≤ v w := fun w =>
    calc α * (u w / a) + β * v w ≤ α * v w + β * v w :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hua_le_v w) hα) _
      _ = v w := by rw [← add_mul, hαβ, one_mul]
  refine ⟨fun w => α * (u w / a) + β * v w, fun w => ?_, ?_, hg_le, fun w => ?_,
    fun w => (hg_le w).trans (hv_le_au w)⟩
  · exact add_nonneg (mul_nonneg hα (div_nonneg (hu w) hapos.le))
      (mul_nonneg hβ (hv w))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, hmix]
  · calc u w = a * (u w / a) := (mul_div_cancel₀ _ hapos.ne').symm
      _ ≤ a * (α * (u w / a) + β * v w) :=
          mul_le_mul_of_nonneg_left (hg_ge w) hapos.le

theorem exists_dominated_pure_pair_of_approxMaxDivLE_both
{Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
(P Q : PMF Outcome) (eps delta : ℝ)
(heps : 0 ≤ eps) (hdelta_lt : delta < 1)
(hPQ : approxMaxDivLE P Q eps delta)
(hQP : approxMaxDivLE Q P eps delta) :
∃ P₀ Q₀ : PMF Outcome,
maxDivLE P₀ Q₀ eps ∧ maxDivLE Q₀ P₀ eps ∧
(∀ w, (1 - delta) * (P₀ w).toReal ≤ (P w).toReal) ∧
(∀ w, (1 - delta) * (Q₀ w).toReal ≤ (Q w).toReal) := by
  have ha1 : (1:ℝ) ≤ Real.exp eps := Real.one_le_exp heps
  have hcap (P Q : PMF Outcome) (w : Outcome) :
      capEnvelope P Q eps w ≤ Real.exp eps * capEnvelope Q P eps w :=
    min_le_mul_min_of_one_le _ _ _ ha1 (Real.exp_pos eps) ENNReal.toReal_nonneg
  have hdiv (P Q : PMF Outcome) (w : Outcome) :
      capEnvelope P Q eps w / Real.exp eps ≤ capEnvelope Q P eps w :=
    (div_le_iff₀' (Real.exp_pos eps)).2 (hcap P Q w)
  have hu : 1 - delta ≤ ∑ w, capEnvelope P Q eps w := by
    linarith [sum_capEnvelope P Q eps, excessMass_le_delta P Q eps delta hPQ]
  have hv : 1 - delta ≤ ∑ w, capEnvelope Q P eps w := by
    linarith [sum_capEnvelope Q P eps, excessMass_le_delta Q P eps delta hQP]
  have hm_pos : (0:ℝ) < 1 - delta := sub_pos.mpr hdelta_lt
  have hl_nonneg := capEnvelope_nonneg P Q eps
  have hr_nonneg := capEnvelope_nonneg Q P eps
  rcases lt_trichotomy (∑ w, capEnvelope P Q eps w)
      (∑ w, capEnvelope Q P eps w) with hlt | heq | hgt
  · obtain ⟨g, hg_nonneg, hg_sum, hg_le_r, hfg, hgf⟩ :=
      exists_shrunk_partner _ _ _ ha1 hl_nonneg hr_nonneg hlt (hdiv P Q) (hcap Q P)
    exact exists_dominated_of_common P Q eps delta _ g _ hl_nonneg hg_nonneg rfl hg_sum hu
      (hm_pos.trans_le hu) hfg hgf (capEnvelope_le_left P Q eps)
      fun w => (hg_le_r w).trans (capEnvelope_le_left Q P eps w)
  · exact exists_dominated_of_common P Q eps delta _ _ _ hl_nonneg hr_nonneg rfl heq.symm hu
      (hm_pos.trans_le hu) (hcap P Q) (hcap Q P) (capEnvelope_le_left P Q eps)
      (capEnvelope_le_left Q P eps)
  · obtain ⟨f, hf_nonneg, hf_sum, hf_le_l, hgf, hfg⟩ :=
      exists_shrunk_partner _ _ _ ha1 hr_nonneg hl_nonneg hgt (hdiv Q P) (hcap P Q)
    exact exists_dominated_of_common P Q eps delta f _ _ hf_nonneg hr_nonneg hf_sum rfl hv
      (hm_pos.trans_le hv) hfg hgf (fun w => (hf_le_l w).trans (capEnvelope_le_left P Q eps w))
      (capEnvelope_le_left Q P eps)

/-- Common-mass transfer: an `alpha`-fraction of ideal mass satisfying the
approximate bound transfers it to the outer distributions, charging the
residual mass `1 - alpha`. No `alpha ≤ 1` hypothesis is needed. -/
theorem approxMaxDivLE_of_common_mass {Outcome : Type*} [Fintype Outcome]
    [Nonempty Outcome] (P Q P₀ Q₀ : PMF Outcome) (alpha E beta : ℝ)
    (halpha : 0 ≤ alpha)
    (hP : ∀ w, alpha * (P₀ w).toReal ≤ (P w).toReal)
    (hQ : ∀ w, alpha * (Q₀ w).toReal ≤ (Q w).toReal)
    (hideal : approxMaxDivLE P₀ Q₀ E beta) :
    approxMaxDivLE P Q E (alpha * beta + 1 - alpha) := by
  classical
  intro s
  have hres_le : (∑ w ∈ s, ((P w).toReal - alpha * (P₀ w).toReal)) ≤ 1 - alpha := by
    have hsub : (∑ w ∈ s, ((P w).toReal - alpha * (P₀ w).toReal)) ≤
        ∑ w, ((P w).toReal - alpha * (P₀ w).toReal) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by
        intro w _ _
        have h := hP w
        linarith)
    have htot : (∑ w, ((P w).toReal - alpha * (P₀ w).toReal)) = 1 - alpha := by
      rw [Finset.sum_sub_distrib, sum_toReal_eq_one P, ← Finset.mul_sum,
        sum_toReal_eq_one P₀, mul_one]
    linarith
  have hPsplit : (∑ w ∈ s, (P w).toReal) =
      alpha * (∑ w ∈ s, (P₀ w).toReal) +
        ∑ w ∈ s, ((P w).toReal - alpha * (P₀ w).toReal) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  have hideal_s := hideal s
  have hscaled : alpha * (∑ w ∈ s, (P₀ w).toReal) ≤
      alpha * (Real.exp E * ∑ w ∈ s, (Q₀ w).toReal + beta) :=
    mul_le_mul_of_nonneg_left hideal_s halpha
  have hQs : alpha * (∑ w ∈ s, (Q₀ w).toReal) ≤ ∑ w ∈ s, (Q w).toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun w _ => hQ w)
  have hexp : 0 ≤ Real.exp E := (Real.exp_pos E).le
  rw [hPsplit]
  have h2 : Real.exp E * (alpha * ∑ w ∈ s, (Q₀ w).toReal) ≤
      Real.exp E * ∑ w ∈ s, (Q w).toReal :=
    mul_le_mul_of_nonneg_left hQs hexp
  linarith

end CSLibExt.Privacy.MaxDivergenceDecomposition
