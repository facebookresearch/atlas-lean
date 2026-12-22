/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Probability.ConditionalProbability
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic


/-! # Neutral clonal drift in a one-dimensional stem-cell niche -/

@[expose] public section

namespace WantedExt.Biology.NeutralClonalDriftWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Clone-size generator: endpoints absorb; each interior size jumps up and down at rate `r`. -/
def cloneSizeRateMatrix (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => if h : 0 < i.val ∧ i.val < N then
    let up : Fin (N + 1) := ⟨i.val + 1, Nat.succ_lt_succ h.2⟩
    let down : Fin (N + 1) := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    (if j = up then r else 0) + (if j = down then r else 0) -
      (if j = i then 2 * r else 0)
  else 0

/-- The clone-size generator is a rate matrix when the cell division rate is positive. -/
theorem cloneSizeRateMatrix_isRateMatrix (N : ℕ) (r : ℝ) (hr : 0 < r) :
    IsRateMatrix (cloneSizeRateMatrix N r) := by
  constructor
  · intro i j hij
    by_cases h : 0 < i.val ∧ i.val < N
    · rw [cloneSizeRateMatrix, dite_eq_left h]
      dsimp only
      rw [ite_eq_right (Ne.symm hij), sub_zero]
      split_ifs <;> linarith
    · rw [cloneSizeRateMatrix, dite_eq_right h]
  · intro i
    by_cases h : 0 < i.val ∧ i.val < N
    · simp only [cloneSizeRateMatrix, dite_eq_left h]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    · simp only [cloneSizeRateMatrix, dite_eq_right h, Finset.sum_const_zero]

/-- Independent jump maps and exponential clocks driving the finite-state CTMC. -/
abbrev CloneNoise (N : ℕ) := ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ

/-- Law of the noise driving the clone-size walk, for `r > 0`: an i.i.d. sequence of steps
`(ξ, E)` on `CloneNoise N`, where `ξ : Fin (N + 1) → Fin (N + 1)` has independent coordinates,
`ξ k` distributed as row `k` of the jump matrix of `cloneSizeRateMatrix N r` (`k - 1` or `k + 1`
with probability `1/2` each for `0 < k < N`, and `ξ k = k` for `k = 0` and `k = N`), and `E` is
an independent rate-1 exponential clock. -/
noncomputable def cloneLaw (N : ℕ) (r : ℝ) (hr : 0 < r) : Measure (CloneNoise N) :=
  ctmcInputMeasure (cloneSizeRateMatrix_isRateMatrix N r hr)

/-- First time the clone size reaches extinction or fixation; infinity if neither is reached. -/
noncomputable def absorptionTime (N : ℕ) (r : ℝ) (k₀ : Fin (N + 1))
    (ω : CloneNoise N) : ℝ≥0∞ :=
  ctmcHittingTime (cloneSizeRateMatrix N r) k₀ {k | k.val = 0 ∨ k.val = N} ω

/-- Fixation at the finite absorption time. -/
def fixationEvent (N : ℕ) (r : ℝ) (k₀ : Fin (N + 1)) : Set (CloneNoise N) :=
  {ω | absorptionTime N r k₀ ω < ∞ ∧
    (ctmcPath (cloneSizeRateMatrix N r) k₀ ω
      (absorptionTime N r k₀ ω).toNNReal).val = N}

end WantedExt.Biology.NeutralClonalDriftWanted
end

namespace WantedExt.Biology.NeutralClonalDriftWanted
open MeasureTheory ProbabilityTheory Set Finset Filter Matrix
open scoped ENNReal NNReal

private abbrev I (N : ℕ) := Fin (N + 1)
private def ix (N k : ℕ) : I N := ⟨min k N, by omega⟩
private lemma val_ix {N k : ℕ} (h : k ≤ N) : (ix N k).val = k := min_eq_left h
private abbrev endSet (N : ℕ) : Set (I N) := {i | i.val = 0 ∨ i.val = N}
private abbrev rate (N : ℕ) (r : ℝ) := cloneSizeRateMatrix N r
private noncomputable abbrev tau (N : ℕ) (r : ℝ) := absorptionTime N r
private abbrev fixes (N : ℕ) (r : ℝ) := fixationEvent N r
private noncomputable abbrev mark (N : ℕ) (r : ℝ) (i : I N) :=
  (fixes N r i).indicator (fun _ => (1 : ℝ≥0∞))
private noncomputable abbrev markedTime (N : ℕ) (r : ℝ) (i : I N) (ω : CloneNoise N) :=
  mark N r i ω * tau N r i ω

-- An affine function is pinned by its values at both endpoints : equal second
-- differences and equal boundary data force equality everywhere on the interval.
private lemma unique_diff {N : ℕ} (hN : 0 < N) (a b : ℕ → ℝ)
    (hz : a 0 = b 0) (hn : a N = b N)
    (hd : ∀ k, k + 2 ≤ N → a (k + 2) - 2 * a (k + 1) + a k = b (k + 2) - 2 * b (k + 1) + b k) :
    ∀ k, k ≤ N → a k = b k := by
  let z := a 1 - b 1
  have lin (k : ℕ) : k ≤ N → a k - b k = (k : ℝ) * z := by
    induction k using Nat.twoStepInduction with
    | zero => intro _; simp [hz]
    | one => intro _; simp [z]
    | more k h₀ h₁ => intro hk; have := hd k hk
                      specialize h₀ (by omega); specialize h₁ (by omega)
                      push_cast at *; linarith
  have h := lin N le_rfl; rw [hn, sub_self, eq_comm, mul_eq_zero] at h
  have h0 : z = 0 := h.resolve_left (by exact_mod_cast hN.ne')
  intro k hk; have h := lin k hk; rw [h0, mul_zero, sub_eq_zero] at h; exact h

private lemma row {N : ℕ} (r : ℝ) {k : ℕ} (hk : k + 2 ≤ N) (j : I N) :
    rate N r (ix N (k + 1)) j = (if j = ix N (k + 2) then r else 0) +
      (if j = ix N k then r else 0) - (if j = ix N (k + 1) then 2 * r else 0) := by
  have h := val_ix (show k + 1 ≤ N by omega)
  simp only [rate, cloneSizeRateMatrix, h, Nat.succ_pos, true_and,
    show k + 1 < N by omega, ↓reduceDIte]
  congr 2 <;> congr 1 <;> congr 1 <;> apply Fin.ext <;>
    simp [ix, min_eq_left (by omega : k + 2 ≤ N),
    min_eq_left (by omega : k ≤ N)]

private lemma diag_in {N : ℕ} (r : ℝ) {k : ℕ} (hk : k + 2 ≤ N) :
    rate N r (ix N (k + 1)) (ix N (k + 1)) = -(2 * r) := by
  rw [row r hk]; simp [ix, Fin.ext_iff, min_eq_left (by omega : k + 1 ≤ N), min_eq_left hk,
    min_eq_left (by omega : k ≤ N)]

private lemma action {N : ℕ} (r : ℝ) {k : ℕ} (hk : k + 2 ≤ N) (f : I N → ℝ) :
    (rate N r *ᵥ f) (ix N (k + 1)) =
      r * (f (ix N (k + 2)) - 2 * f (ix N (k + 1)) + f (ix N k)) := by
  simp only [mulVec, dotProduct, row r hk, sub_mul, add_mul, ite_mul, zero_mul,
    sum_sub_distrib, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma jump_row {N : ℕ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k + 2 ≤ N) (j : I N) :
    ctmcJumpMatrix (rate N r) (ix N (k + 1)) j =
      (if j = ix N (k + 2) then 1 / 2 else 0) + (if j = ix N k then 1 / 2 else 0) := by
  rw [ctmcJumpMatrix, diag_in r hk]; simp only [neg_neg, neg_eq_zero, mul_eq_zero,
    hr.ne', OfNat.ofNat_ne_zero, or_self, ↓reduceIte]
  rw [row r hk]; split_ifs <;> simp_all [ix, Fin.ext_iff,
    min_eq_left (by omega : k + 1 ≤ N), min_eq_left (by omega : k ≤ N)] <;> field_simp


private lemma step_avg {N : ℕ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k + 2 ≤ N) (f : I N → ℝ≥0∞) :
    (∑ j, ENNReal.ofReal (ctmcJumpMatrix (rate N r) (ix N (k + 1)) j) * f j) =
      (2 : ℝ≥0∞)⁻¹ * f (ix N (k + 2)) + (2 : ℝ≥0∞)⁻¹ * f (ix N k) := by
  have term (j : I N) : ENNReal.ofReal (ctmcJumpMatrix (rate N r) (ix N (k + 1)) j) * f j =
      (if j = ix N (k + 2) then (2 : ℝ≥0∞)⁻¹ * f j else 0) +
        (if j = ix N k then (2 : ℝ≥0∞)⁻¹ * f j else 0) := by
    rw [jump_row hr hk]; split_ifs <;> norm_num [add_mul, ENNReal.ofReal_div_of_pos]
    simp_all [ix, Fin.ext_iff, min_eq_left (by omega : k ≤ N)]
  simp [term, sum_add_distrib]

private lemma interior_ix {N k : ℕ} (hk : k + 2 ≤ N) : ix N (k + 1) ∉ endSet N := by
  change ¬ (_ = 0 ∨ _ = N); rw [val_ix (by omega)]; omega

private lemma tau_meas {N : ℕ} {r : ℝ} (hr : 0 < r) (i : I N) :
    AEMeasurable (tau N r i) (cloneLaw N r hr) :=
  (cloneSizeRateMatrix_isRateMatrix N r hr).aemeasurable_ctmcHittingTime _ i

private lemma fixes_meas {N : ℕ} {r : ℝ} (hr : 0 < r) (i : I N) :
    NullMeasurableSet (fixes N r i) (cloneLaw N r hr) := by
  have h := tau_meas hr i
  change NullMeasurableSet ({ω | tau N r i ω < ∞} ∩
    {ω | (ctmcPath (rate N r) i ω (tau N r i ω).toNNReal).val = N}) _
  refine (nullMeasurableSet_lt h aemeasurable_const).inter ?_
  have hm := (measurable_ctmcPath_uncurry (Q := rate N r) i).comp_aemeasurable
    ((ENNReal.measurable_toNNReal.comp_aemeasurable h).prodMk aemeasurable_id)
  exact hm.nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {k : I N | k.val = N}))

private lemma mark_meas {N : ℕ} {r : ℝ} (hr : 0 < r) (i : I N) :
    AEMeasurable (mark N r i) (cloneLaw N r hr) := aemeasurable_const.indicator₀ (fixes_meas hr i)

private lemma boundary {N : ℕ} (r : ℝ) (i : I N) (hi : i ∈ endSet N) (ω : CloneNoise N) :
    tau N r i ω = 0 ∧ (ω ∈ fixes N r i ↔ i.val = N) := by
  have hd : rate N r i i = 0 := by
    change i.val = 0 ∨ i.val = N at hi
    rcases hi with h | h <;> simp [rate, cloneSizeRateMatrix, h]
  have hold : ctmcHoldingTime (rate N r) i ω 0 = ∞ := by simp [ctmcHoldingTime, ctmcJumpChain, hd]
  have t : tau N r i ω = 0 := ctmcHittingTime_eq_zero hi (hold ▸ ENNReal.zero_lt_top)
  refine ⟨t, ?_⟩; change (tau N r i ω < ∞ ∧ (ctmcPath _ i ω (tau N r i ω).toNNReal).val = N) ↔ _
  rw [t, ENNReal.toNNReal_zero, ctmcPath_eq_ite, ite_eq_left (by simp [hold])]; simp

private lemma mark_restart {N : ℕ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k + 2 ≤ N)
    (ω : CloneNoise N) :
    mark N r (ix N (k + 1)) ω = mark N r ((ω 0).1 (ix N (k + 1))) (ctmcShift 1 ω) := by
  classical
  let i := ix N (k + 1)
  let j := (ω 0).1 i
  let rest := ctmcShift 1 ω
  let S := ctmcHoldingTime (rate N r) i ω 0
  have d : rate N r i i ≠ 0 := by
    rw [diag_in r hk]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hr.ne')
  have fin : S ≠ ∞ := by simp [S, ctmcHoldingTime, ctmcJumpChain, d]
  have T : tau N r i ω = S + tau N r j rest := ctmcHittingTime_eq_add (interior_ix hk) ω
  have event : ω ∈ fixes N r i ↔ rest ∈ fixes N r j := by
    change (tau N r i ω < ∞ ∧ (ctmcPath _ i ω (tau N r i ω).toNNReal).val = N) ↔ _
    by_cases t : tau N r j rest = ∞
    · change _ ↔ (tau N r j rest < ∞ ∧ _); simp [T, t]
    · change _ ↔ (tau N r j rest < ∞ ∧ _)
      have time : ctmcJumpTime (rate N r) i ω 1 = S := by simp [ctmcJumpTime, S]
      rw [T, ENNReal.toNNReal_add fin t, ← time, ctmcPath_jumpTime_add i ω 1 (time ▸ fin)]
      simp [time, lt_top_iff_ne_top, fin, t, j, rest, ctmcJumpChain]
  change (fixes N r i).indicator _ ω = (fixes N r j).indicator _ rest
  by_cases h : ω ∈ fixes N r i
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (event.mp h)]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt event.mpr h)]

private noncomputable abbrev meanT (N : ℕ) {r : ℝ} (hr : 0 < r) (i : I N) :=
  ∫⁻ ω, tau N r i ω ∂cloneLaw N r hr
private noncomputable abbrev prob (N : ℕ) {r : ℝ} (hr : 0 < r) (i : I N) :=
  ∫⁻ ω, mark N r i ω ∂cloneLaw N r hr
private noncomputable abbrev reward (N : ℕ) {r : ℝ} (hr : 0 < r) (i : I N) :=
  ∫⁻ ω, markedTime N r i ω ∂cloneLaw N r hr

private lemma prob_measure {N : ℕ} {r : ℝ} (hr : 0 < r) (i : I N) :
    prob N hr i = cloneLaw N r hr (fixes N r i) := by
  rw [prob, mark, lintegral_indicator₀ (fixes_meas hr i), setLIntegral_one]

private lemma recursions {N : ℕ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k + 2 ≤ N) :
    let i := ix N (k + 1)
    prob N hr i = (2 : ℝ≥0∞)⁻¹ * prob N hr (ix N (k + 2)) + (2 : ℝ≥0∞)⁻¹ * prob N hr (ix N k) ∧
    reward N hr i = ENNReal.ofReal (1 / (2 * r)) * prob N hr i +
      ((2 : ℝ≥0∞)⁻¹ * reward N hr (ix N (k + 2)) + (2 : ℝ≥0∞)⁻¹ * reward N hr (ix N k)) := by
  let i := ix N (k + 1)
  let R (ω : CloneNoise N) := mark N r ((ω 0).1 i) (ctmcShift 1 ω)
  let W (ω : CloneNoise N) := markedTime N r ((ω 0).1 i) (ctmcShift 1 ω)
  let S (ω : CloneNoise N) := ctmcHoldingTime (rate N r) i ω 0
  have d : rate N r i i ≠ 0 := by
    rw [diag_in r hk]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hr.ne')
  have hQ := cloneSizeRateMatrix_isRateMatrix N r hr
  obtain ⟨_, pr, hclock⟩ := hQ.ctmcRestart_integrals i d (G := mark N r) (mark_meas hr)
  obtain ⟨hm, wt, _⟩ := hQ.ctmcRestart_integrals i d (G := markedTime N r)
    (fun j => (mark_meas hr j).mul (tau_meas hr j))
  have same : R = mark N r i := funext fun ω => (mark_restart hr hk ω).symm
  change (∫⁻ ω, R ω ∂cloneLaw N r hr) = _ at pr
  change (∫⁻ ω, S ω * R ω ∂cloneLaw N r hr) = _ * ∫⁻ ω, R ω ∂cloneLaw N r hr at hclock
  have ec : (∫⁻ ω, S ω * R ω ∂cloneLaw N r hr) = ENNReal.ofReal (1 / (2 * r)) * prob N hr i := by
    rw [hclock, same]; change ENNReal.ofReal (1 / -rate N r (ix N (k + 1)) (ix N (k + 1))) * _ = _
    rw [diag_in r hk, neg_neg]
  rw [same, step_avg hr hk] at pr
  rw [step_avg hr hk] at wt
  refine ⟨pr, ?_⟩
  have split (ω : CloneNoise N) : markedTime N r i ω = S ω * R ω + W ω := by
    have h : tau N r i ω = S ω + tau N r ((ω 0).1 i) (ctmcShift 1 ω) :=
      ctmcHittingTime_eq_add (interior_ix hk) ω
    change mark N r i ω * tau N r i ω = _; rw [h, ← same, mul_add, mul_comm (R ω)]
  change (∫⁻ ω, markedTime N r i ω ∂cloneLaw N r hr) = _
  change AEMeasurable W (cloneLaw N r hr) at hm
  simp_rw [split]; rw [lintegral_add_right' _ hm, ec]; exact congrArg (_ + ·) wt

private noncomputable def timeFormula (N : ℕ) (r : ℝ) (x : ℝ) := x * (N - x) / (2 * r)
private noncomputable def weightedFormula (N : ℕ) (r : ℝ) (x : ℝ) :=
  x * ((N : ℝ) ^ 2 - x ^ 2) / (6 * r * N)

private lemma mean_formula {N : ℕ} {r : ℝ} (hN : 0 < N) (hr : 0 < r) (i : I N) :
    meanT N hr i = ENNReal.ofReal (timeFormula N r i.val) := by
  let m (j : I N) := timeFormula N r j.val
  have m0 (j : I N) : 0 ≤ m j := by
    have h : (j.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity)
  have eq (k : ℕ) (hk : k + 2 ≤ N) :
      r * (m (ix N (k + 2)) - 2 * m (ix N (k + 1)) + m (ix N k)) = -1 := by
    simp only [m, timeFormula, val_ix hk, val_ix (show k + 1 ≤ N by omega),
      val_ix (show k ≤ N by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hr.ne']; ring
  have solves (j : I N) (hj : j ∉ endSet N) : (rate N r *ᵥ m) j = -1 := by
    change ¬(j.val = 0 ∨ j.val = N) at hj
    let k := j.val - 1
    have hk : k + 2 ≤ N := by dsimp [k]; omega
    have ej : j = ix N (k + 1) := Fin.ext (by rw [val_ix (by omega)]; dsimp [k]; omega)
    rw [ej, action r hk, eq k hk]
  obtain ⟨le, zero, rec⟩ := (cloneSizeRateMatrix_isRateMatrix N r hr).ctmcHittingTime_backward
    (A := endSet N) m0 solves
  let a (k : ℕ) := (meanT N hr (ix N k)).toReal
  let b (k : ℕ) := m (ix N k)
  have edges (k : ℕ) (hk : k = 0 ∨ k = N) : a k = b k := by
    have h : ix N k ∈ endSet N := by rcases hk with rfl | rfl <;> simp [endSet, ix]
    have e := zero _ h
    change a k = 0 at e
    rw [e]; rcases hk with rfl | rfl <;> simp [b, m, timeFormula, ix]
  have solution := unique_diff hN a b (edges 0 (Or.inl rfl)) (edges N (Or.inr rfl)) (by
    intro k hk
    have e := rec _ (interior_ix hk); rw [action r hk] at e
    exact mul_left_cancel₀ hr.ne' (e.trans (eq k hk).symm)) i.val (Nat.le_of_lt_succ i.isLt)
  have ei : ix N i.val = i := Fin.ext (val_ix (Nat.le_of_lt_succ i.isLt))
  dsimp only [a, b] at solution; rw [ei] at solution
  have fin : meanT N hr i ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le i)
  rw [← ENNReal.ofReal_toReal fin, solution]

private lemma marked_bounds {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (i : I N) :
    prob N hr i ≠ ∞ ∧ reward N hr i ≠ ∞ := by
  have hp : IsProbabilityMeasure (cloneLaw N r hr) := by unfold cloneLaw; infer_instance
  refine ⟨prob_measure hr i ▸ measure_ne_top _ _, ?_⟩
  have le : reward N hr i ≤ meanT N hr i := by
    apply lintegral_mono; intro ω
    by_cases h : ω ∈ fixes N r i
    · simp [markedTime, mark, Set.indicator_of_mem h]
    · simp [markedTime, mark, Set.indicator_of_notMem h]
  rw [mean_formula hN hr i] at le; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top le

private lemma endpoint_values {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    prob N hr (ix N 0) = 0 ∧ prob N hr (ix N N) = 1 ∧
      reward N hr (ix N 0) = 0 ∧ reward N hr (ix N N) = 0 := by
  have hp : IsProbabilityMeasure (cloneLaw N r hr) := by unfold cloneLaw; infer_instance
  have H (k : ℕ) (hk : k = 0 ∨ k = N) : ix N k ∈ endSet N := by
    rcases hk with rfl | rfl <;> simp [endSet, ix]
  have T (k : ℕ) (hk : k = 0 ∨ k = N) : reward N hr (ix N k) = 0 := by
    change (∫⁻ ω, mark N r (ix N k) ω * tau N r (ix N k) ω ∂_) = 0
    simp_rw [(boundary r _ (H k hk) _).1, mul_zero]; simp
  refine ⟨?_, ?_, T _ (Or.inl rfl), T _ (Or.inr rfl)⟩
  · have e : fixes N r (ix N 0) = ∅ := by
      ext ω; rw [(boundary r _ (H _ (Or.inl rfl)) _).2]; simp [ix, hN.ne]
    rw [prob_measure, e, measure_empty]
  · have e : fixes N r (ix N N) = Set.univ := by
      ext ω; rw [(boundary r _ (H _ (Or.inr rfl)) _).2]; simp [ix]
    rw [prob_measure, e, measure_univ]

private lemma real_avg {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ((2 : ℝ≥0∞)⁻¹ * x + (2 : ℝ≥0∞)⁻¹ * y).toReal = x.toReal / 2 + y.toReal / 2 := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hx)
    (ENNReal.mul_ne_top (by norm_num) hy)]
  simp; ring

private lemma prob_formula {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (i : I N) :
    (prob N hr i).toReal = (i.val : ℝ) / N := by
  let a (k : ℕ) := (prob N hr (ix N k)).toReal
  obtain ⟨p0, pN, _, _⟩ := endpoint_values hN hr
  have nh : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have sol := unique_diff hN a (fun k => (k : ℝ) / N) (by simp [a, p0]) (by simp [a, pN, nh]) (by
    intro k hk
    have e := congrArg ENNReal.toReal (recursions hr hk).1
    rw [real_avg (marked_bounds hN hr _).1 (marked_bounds hN hr _).1] at e
    change a (k + 1) = a (k + 2) / 2 + a k / 2 at e
    push_cast; linear_combination -2 * e) i.val (Nat.le_of_lt_succ i.isLt)
  simpa only [a, show ix N i.val = i from Fin.ext (val_ix (Nat.le_of_lt_succ i.isLt))] using sol

private lemma reward_formula {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (i : I N) :
    (reward N hr i).toReal = weightedFormula N r i.val := by
  let a (k : ℕ) := (reward N hr (ix N k)).toReal
  have nr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨_, _, w0, wN⟩ := endpoint_values hN hr
  have sol := unique_diff hN a (fun k => weightedFormula N r k) (by simp [a, w0, weightedFormula])
    (by simp [a, wN, weightedFormula]) (by
      intro k hk
      have e := congrArg ENNReal.toReal (recursions hr hk).2
      have fin (j : I N) := (marked_bounds hN hr j).2
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (marked_bounds hN hr _).1)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (fin _),
          ENNReal.mul_ne_top (by norm_num) (fin _)⟩), real_avg (fin _) (fin _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), prob_formula hN hr,
        val_ix (show k + 1 ≤ N by omega)] at e
      change a (k + 1) = 1 / (2 * r) * (((k + 1 : ℕ) : ℝ) / N) + (a (k + 2) / 2 + a k / 2) at e
      unfold weightedFormula; push_cast at *; field_simp [hr.ne', nr] at e ⊢; linarith only [e])
    i.val (Nat.le_of_lt_succ i.isLt)
  simpa only [a, show ix N i.val = i from Fin.ext (val_ix (Nat.le_of_lt_succ i.isLt))] using sol

private lemma cond_time {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (i : I N) (hi : 0 < i.val) :
    (∫⁻ ω, tau N r i ω ∂ProbabilityTheory.cond (cloneLaw N r hr) (fixes N r i)) =
      ENNReal.ofReal (((N : ℝ) ^ 2 - (i.val : ℝ) ^ 2) / (6 * r)) := by
  have marked : (fixes N r i).indicator (tau N r i) = markedTime N r i := by
    funext ω; by_cases h : ω ∈ fixes N r i
    · simp [markedTime, mark, Set.indicator_of_mem h]
    · simp [markedTime, mark, Set.indicator_of_notMem h]
  rw [ProbabilityTheory.cond, lintegral_smul_measure, ← lintegral_indicator₀ (fixes_meas hr i),
    marked, ← prob_measure hr i]; change (prob N hr i)⁻¹ * reward N hr i = _
  have p := congrArg ENNReal.ofReal (prob_formula hN hr i)
  have w := congrArg ENNReal.ofReal (reward_formula hN hr i)
  rw [ENNReal.ofReal_toReal (marked_bounds hN hr _).1] at p
  rw [ENNReal.ofReal_toReal (marked_bounds hN hr _).2] at w
  have hp : 0 < (i.val : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast hi) (by exact_mod_cast hN)
  rw [p, w, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  congr 1; unfold weightedFormula; field_simp [hr.ne', show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne',
    show (i.val : ℝ) ≠ 0 by exact_mod_cast hi.ne']

/-- For `N ≥ 2`, `r > 0` and `0 < k₀` (so `0 < k₀ ≤ N`, as `k₀ : Fin (N + 1)`), the clone-size
walk started at `k₀` (rate `r` to each neighbour in the interior, absorbed at `0` and `N`) has
fixation probability `k₀ / N`, almost surely finite absorption time with mean
`k₀ * (N - k₀) / (2 * r)`, and conditional mean fixation time `(N² - k₀²) / (6 * r)`; started
from one cell the conditional mean is `(N² - 1) / (6 * r)`. Expectations are nonnegative
extended integrals, and fixation uses normalized event conditioning. At `k₀ = N` the values are
`1`, `0` and `0`. -/
public theorem neutral_clonal_drift_of_pos (N : ℕ) (hN : 2 ≤ N) (r : ℝ) (hr : 0 < r)
    (k₀ : Fin (N + 1)) (hk₀ : 0 < k₀.val) :
    cloneLaw N r hr (fixationEvent N r k₀) = ENNReal.ofReal ((k₀.val : ℝ) / N) ∧
    cloneLaw N r hr {ω | absorptionTime N r k₀ ω < ∞} = 1 ∧
    (∫⁻ ω, absorptionTime N r k₀ ω ∂cloneLaw N r hr) =
      ENNReal.ofReal ((k₀.val : ℝ) * ((N : ℝ) - k₀.val) / (2 * r)) ∧
    (∫⁻ ω, absorptionTime N r k₀ ω
      ∂cond (cloneLaw N r hr) (fixationEvent N r k₀)) =
      ENNReal.ofReal (((N : ℝ) ^ 2 - (k₀.val : ℝ) ^ 2) / (6 * r)) ∧
    (let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN)⟩
     (∫⁻ ω, absorptionTime N r one ω
       ∂cond (cloneLaw N r hr) (fixationEvent N r one)) =
       ENNReal.ofReal (((N : ℝ) ^ 2 - 1) / (6 * r))) := by
  have npos : 0 < N := by omega
  have hprob : IsProbabilityMeasure (cloneLaw N r hr) := by unfold cloneLaw; infer_instance
  have pf := congrArg ENNReal.ofReal (prob_formula npos hr k₀)
  rw [ENNReal.ofReal_toReal (marked_bounds npos hr k₀).1,prob_measure] at pf
  have avg := mean_formula npos hr k₀
  have fin : meanT N hr k₀ ≠ ∞ := avg.trans_ne ENNReal.ofReal_ne_top
  have ae := ae_lt_top' (tau_meas hr k₀) fin
  refine ⟨pf,?_,avg,cond_time npos hr k₀ hk₀,?_⟩
  · exact (ae_iff_measure_eq (nullMeasurableSet_lt (tau_meas hr k₀) aemeasurable_const)).mp ae
      |>.trans measure_univ
  · let one : I N := ⟨1,by omega⟩
    change (∫⁻ ω, tau N r one ω ∂ProbabilityTheory.cond _ (fixes N r one)) = _
    simpa [one] using cond_time npos hr one (Nat.zero_lt_one)


/-- For `N ≥ 2` and `r > 0`, the clone-size walk on `{0,…,N}` jumps to each neighbour at rate `r` in
the interior and is absorbed at `0` or `N`.
The CTMC starts deterministically at `k₀`, so conditioning on the initial size is built into
its path. For `0 < k₀ < N`, fixation has probability `k₀ / N`, absorption is almost surely
finite, the mean absorption time is `k₀ * (N - k₀) / (2 * r)`, and the conditional mean
fixation time is `(N² - k₀²) / (6 * r)`. Starting from one labelled cell gives
`(N² - 1) / (6 * r)`. Expectations use nonnegative extended integrals, and fixation uses
normalized event conditioning, retaining infinite times until finiteness is asserted.

Sources: C. Lopez-Garcia, A. M. Klein, B. D. Simons, and D. J. Winton,
"Intestinal Stem Cell Replacement Follows a Pattern of Neutral Drift", Science 330(6005)
(2010), 822–825, Supporting Online Material, https://doi.org/10.1126/science.1196236;
H. J. Snippert et al., "Intestinal Crypt Homeostasis Results from Neutral Competition
between Symmetrically Dividing Lgr5 Stem Cells", Cell 143(1) (2010), 134–144,
https://doi.org/10.1016/j.cell.2010.09.016; W. J. Ewens, Mathematical Population Genetics:
I. Theoretical Introduction, 2nd ed., Springer (2004), Ch. 2, §2.11,
https://doi.org/10.1007/978-0-387-21822-9. -/
-- The proof does not use `_hkN`; it is kept so that the type matches the wanted statement.
-- `neutral_clonal_drift_of_pos` is the version without it.
@[deprecated_arg hkN _hkN (since := "2026-12-14")]
public theorem neutral_clonal_drift (N : ℕ) (hN : 2 ≤ N) (r : ℝ) (hr : 0 < r)
    (k₀ : Fin (N + 1)) (hk₀ : 0 < k₀.val) (_hkN : k₀.val < N) :
    cloneLaw N r hr (fixationEvent N r k₀) = ENNReal.ofReal ((k₀.val : ℝ) / N) ∧
    cloneLaw N r hr {ω | absorptionTime N r k₀ ω < ∞} = 1 ∧
    (∫⁻ ω, absorptionTime N r k₀ ω ∂cloneLaw N r hr) =
      ENNReal.ofReal ((k₀.val : ℝ) * ((N : ℝ) - k₀.val) / (2 * r)) ∧
    (∫⁻ ω, absorptionTime N r k₀ ω
      ∂cond (cloneLaw N r hr) (fixationEvent N r k₀)) =
      ENNReal.ofReal (((N : ℝ) ^ 2 - (k₀.val : ℝ) ^ 2) / (6 * r)) ∧
    (let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN)⟩
     (∫⁻ ω, absorptionTime N r one ω
       ∂cond (cloneLaw N r hr) (fixationEvent N r one)) =
       ENNReal.ofReal (((N : ℝ) ^ 2 - 1) / (6 * r))) :=
  neutral_clonal_drift_of_pos N hN r hr k₀ hk₀

end WantedExt.Biology.NeutralClonalDriftWanted
