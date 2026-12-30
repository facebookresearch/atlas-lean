/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Relative upper confidence bounds for dueling bandits

In a dueling bandit, each round compares two arms, and only the winner of the comparison is
observed. An arm `a` is a Condorcet winner when it beats every other arm `j` with probability
`p_j > 1/2`. The relative upper confidence bound rule keeps, for every ordered pair of arms, the
fraction of won comparisons plus a confidence width `√(α ln t / N)`; it takes as champion an arm
whose upper bounds against all arms are at least `1/2`, and as challenger an arm with the largest
upper bound against the champion.

Only the comparisons with the winner `a` are random here: the outcomes of the comparisons of `a`
with an arm `j` are independent with mean `p_j`, while the outcomes between two other arms are
arbitrary. In a round where every mean of the comparisons with `a` is at least its lower
confidence bound, `a` is a plausible champion, an arm other than `a` is never compared with
itself, and the pair compared has had at most `4 α ln t / m²` earlier comparisons, where `m` is
its smaller nonzero gap `p_j - 1/2`.

* `relativeUCB_regret_le`: for every champion rule, the regret after `n` rounds is at most
  `Δ_max B + ∑_{i < j} ((Δ_i + Δ_j) / 2) (4 α ln n / m_ij² + 1)`, where the number `B` of bad
  rounds has `E B ≤ (K - 1) / (2 (α - 1))`.
* `relativeUCB_keep_regret_le`: if the champion is kept while it stays plausible, the regret is
  at most `∑_{j ≠ a} (2 α ln n / Δ_j + Δ_j / 2) + 2 Δ_max (T + D ln (2 D))`, where the last bad
  round `T` has `E T ≤ (K - 1) α / (α - 1)`.

## References

* [M. Zoghi, S. Whiteson, R. Munos and M. de Rijke, *Relative upper confidence bound for the
  K-armed dueling bandit problem*, Proceedings of the 31st International Conference on Machine
  Learning, PMLR 32(2), 10–18, 2014][zoghi2014relative] (read: Sections 4 and 5; pages are those
  of the proceedings).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.DuelingBandit

-- Bernoulli's inequality for a negative exponent.
private theorem one_add_mul_le_rpow_neg {z r : ℝ} (hz1 : z < 1) (hr : 0 ≤ r) :
    1 + r * z ≤ (1 - z) ^ (-r) := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have h1 : Real.log (1 - z) ≤ -z := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - z by linarith)
    linarith
  have h2 : r * z ≤ Real.log (1 - z) * -r := by nlinarith
  linarith [Real.add_one_le_exp (Real.log (1 - z) * -r)]

-- One step of the comparison of a sum with an integral.
private theorem rpow_neg_le_sub {x β : ℝ} (hx : 0 < x) (hβ : 1 < β) :
    (x + 1) ^ (-β) ≤ (x ^ (1 - β) - (x + 1) ^ (1 - β)) / (β - 1) := by
  have hr : 0 < β - 1 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  set z := 1 / (x + 1) with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one hx1]; linarith
  have hB := one_add_mul_le_rpow_neg hz1 hr.le
  have hxz : x = (1 - z) * (x + 1) := by rw [hz]; field_simp; ring
  have e1 : x ^ (1 - β) = (1 - z) ^ (-(β - 1)) * (x + 1) ^ (-(β - 1)) := by
    rw [← Real.mul_rpow (by linarith) hx1.le, ← hxz]
    ring_nf
  have e2 : (x + 1) ^ (-β) = (x + 1) ^ (-(β - 1)) * z := by
    rw [hz, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx1]
    ring_nf
  have e3 : (x + 1) ^ (1 - β) = (x + 1) ^ (-(β - 1)) := by ring_nf
  have hpos : 0 < (x + 1) ^ (-(β - 1)) := Real.rpow_pos_of_pos hx1 _
  rw [e1, e2, e3, le_div_iff₀ hr]
  nlinarith

-- The comparison of a sum with an integral: `∑_{u < N} (a + u + 1) ^ (-β) ≤ a ^ (1 - β) / (β - 1)`.
private theorem sum_rpow_neg_le {β : ℝ} (hβ : 1 < β) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ u ∈ range N, (a + u + 1) ^ (-β) ≤ a ^ (1 - β) / (β - 1) := by
  have hr : 0 < β - 1 := by linarith
  have h : ∀ u : ℕ, (a + u + 1) ^ (-β) ≤
      ((a + (u : ℕ)) ^ (1 - β) - (a + ((u + 1 : ℕ) : ℝ)) ^ (1 - β)) / (β - 1) := by
    intro u
    have := rpow_neg_le_sub (x := a + u) (by positivity) hβ
    push_cast
    rwa [← add_assoc]
  calc ∑ u ∈ range N, (a + u + 1) ^ (-β)
      ≤ ∑ u ∈ range N, ((a + (u : ℕ)) ^ (1 - β) - (a + ((u + 1 : ℕ) : ℝ)) ^ (1 - β)) / (β - 1) :=
        sum_le_sum fun u _ => h u
    _ = (a ^ (1 - β) - (a + N) ^ (1 - β)) / (β - 1) := by
        rw [← Finset.sum_div, Finset.sum_range_sub' (fun u : ℕ => (a + (u : ℝ)) ^ (1 - β))]
        simp
    _ ≤ a ^ (1 - β) / (β - 1) := by
        gcongr
        linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ a + N by positivity) (1 - β)]

-- `∑_{t < N} (t - 1) t^{-2α} ≤ 1 / (2α - 2)`.
private theorem sum_mul_rpow_le {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ∑ t ∈ range N, ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α)) ≤ 1 / (2 * α - 2) := by
  set f : ℕ → ℝ := fun t => ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α))
  have hf : ∀ t, 0 ≤ f t := fun t =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
  calc ∑ t ∈ range N, f t ≤ ∑ t ∈ range (2 + N), f t :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t _ _ => hf t
    _ = ∑ u ∈ range N, f (2 + u) := by
        rw [Finset.sum_range_add]
        simp [f, Finset.sum_range_succ]
    _ ≤ ∑ u ∈ range N, ((1 : ℝ) + u + 1) ^ (-(2 * α - 1)) := by
        refine sum_le_sum fun u _ => ?_
        have hpos : (0 : ℝ) < 2 + u := by positivity
        have e : ((1 : ℝ) + u + 1) = ((2 + u : ℕ) : ℝ) := by push_cast; ring
        rw [e]
        simp only [f]
        have e2 : ((2 + u : ℕ) : ℝ) ^ (-(2 * α - 1)) =
            ((2 + u : ℕ) : ℝ) * ((2 + u : ℕ) : ℝ) ^ (-(2 * α)) := by
          rw [show -(2 * α - 1) = 1 + -(2 * α) by ring, Real.rpow_add (by positivity),
            Real.rpow_one]
        rw [e2]
        gcongr
        exact_mod_cast Nat.sub_le _ _
    _ ≤ (1 : ℝ) ^ (1 - (2 * α - 1)) / (2 * α - 1 - 1) := sum_rpow_neg_le (by linarith) one_pos N
    _ = 1 / (2 * α - 2) := by rw [Real.one_rpow]; ring_nf

-- `∑_{s < N} max(m, s + 2)^{-2α} ≤ (2α / (2α - 1)) m^{1 - 2α}` for `m ≥ 1`.
private theorem sum_max_rpow_le {α : ℝ} (hα : 1 / 2 < α) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ s ∈ range N, ((max m (s + 2) : ℕ) : ℝ) ^ (-(2 * α)) ≤
      2 * α / (2 * α - 1) * (m : ℝ) ^ (1 - 2 * α) := by
  set f : ℕ → ℝ := fun s => ((max m (s + 2) : ℕ) : ℝ) ^ (-(2 * α))
  have hf : ∀ s, 0 ≤ f s := fun s => Real.rpow_nonneg (by positivity) _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∑ s ∈ range (m - 1), f s ≤ (m : ℝ) ^ (1 - 2 * α) := by
    have : ∀ s ∈ range (m - 1), f s = (m : ℝ) ^ (-(2 * α)) := by
      intro s hs
      rw [mem_range] at hs
      simp only [f]
      rw [max_eq_left (by omega)]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul,
      show (1 : ℝ) - 2 * α = 1 + -(2 * α) by ring, Real.rpow_add hm0, Real.rpow_one]
    gcongr
    omega
  have h2 : ∑ u ∈ range N, f (m - 1 + u) ≤ (m : ℝ) ^ (1 - 2 * α) / (2 * α - 1) := by
    have e : ∀ u ∈ range N, f (m - 1 + u) = ((m : ℝ) + u + 1) ^ (-(2 * α)) := by
      intro u _
      simp only [f]
      rw [max_eq_right (by omega)]
      congr 1
      push_cast [show m - 1 + u + 2 = m + u + 1 by omega]
      ring
    rw [sum_congr rfl e]
    have := sum_rpow_neg_le (β := 2 * α) (by linarith) hm0 N
    exact this
  calc ∑ s ∈ range N, f s ≤ ∑ s ∈ range (m - 1 + N), f s :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t _ _ => hf t
    _ = ∑ s ∈ range (m - 1), f s + ∑ u ∈ range N, f (m - 1 + u) := Finset.sum_range_add _ _ _
    _ ≤ (m : ℝ) ^ (1 - 2 * α) + (m : ℝ) ^ (1 - 2 * α) / (2 * α - 1) := add_le_add h1 h2
    _ = 2 * α / (2 * α - 1) * (m : ℝ) ^ (1 - 2 * α) := by
        have : (2 * α - 1) ≠ 0 := by linarith
        field_simp
        ring

-- `∑_{m < N} (m + 1)^{1 - 2α} ≤ (2α - 1) / (2α - 2)`.
private theorem sum_succ_rpow_le {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ∑ m ∈ range N, ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) ≤ (2 * α - 1) / (2 * α - 2) := by
  set f : ℕ → ℝ := fun m => ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α)
  have hf : ∀ s, 0 ≤ f s := fun s => Real.rpow_nonneg (by positivity) _
  calc ∑ m ∈ range N, f m ≤ ∑ m ∈ range (1 + N), f m :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t _ _ => hf t
    _ = f 0 + ∑ u ∈ range N, f (1 + u) := by rw [Finset.sum_range_add]; simp
    _ ≤ 1 + (1 : ℝ) ^ (1 - (2 * α - 1)) / (2 * α - 1 - 1) := by
        gcongr
        · simp [f]
        · have e : ∀ u ∈ range N, f (1 + u) = ((1 : ℝ) + u + 1) ^ (-(2 * α - 1)) := by
            intro u _
            simp only [f]
            congr 1
            · push_cast; ring
            · ring
          rw [sum_congr rfl e]
          exact sum_rpow_neg_le (by linarith) one_pos N
    _ = (2 * α - 1) / (2 * α - 2) := by
        rw [Real.one_rpow]
        have : 2 * α - 2 ≠ 0 := by linarith
        rw [show 2 * α - 1 - 1 = 2 * α - 2 by ring]
        field_simp
        ring

-- Hoeffding's inequality for the mean of the first `s` of independent variables in `[0, 1]`.
private theorem measure_mean_lt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ r, Measurable (X r))
    (hX01 : ∀ r, ∀ᵐ ω ∂μ, X r ω ∈ Set.Icc (0 : ℝ) 1) (hind : iIndepFun X μ) {p : ℝ}
    (hp : ∀ r, ∫ ω, X r ω ∂μ = p) {s : ℕ} (hs : 1 ≤ s) {L : ℝ} (hL : 0 ≤ L) :
    μ {ω | (∑ r ∈ range s, X r ω) / s < p - √(L / s)} ≤ ENNReal.ofReal (Real.exp (-(2 * L))) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set Y : ℕ → Ω → ℝ := fun r ω => p - X r ω
  have hY : ∀ r, HasSubgaussianMGF (Y r) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro r
    have h := (hasSubgaussianMGF_of_mem_Icc (hX r).aemeasurable (hX01 r)).neg
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Y, hp r, Pi.neg_apply]
    ring
  have hindY : iIndepFun Y μ :=
    hind.comp (fun _ x => p - x) fun _ => measurable_const.sub measurable_id
  set ε : ℝ := s * √(L / s)
  have hε : 0 ≤ ε := by positivity
  have hsub : {ω | (∑ r ∈ range s, X r ω) / s < p - √(L / s)} ⊆
      {ω | ε ≤ ∑ r ∈ range s, Y r ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [div_lt_iff₀ hs0] at hω
    simp only [Y, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ε]
    nlinarith
  have hH := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindY (n := s)
    (fun r _ => hY r) hε
  have hε2 : ε ^ 2 = s * L := by
    simp only [ε]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ) := by
    simp
    norm_num
  calc μ {ω | (∑ r ∈ range s, X r ω) / s < p - √(L / s)}
      ≤ μ {ω | ε ≤ ∑ r ∈ range s, Y r ω} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | ε ≤ ∑ r ∈ range s, Y r ω}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * L))) := by
        refine ENNReal.ofReal_le_ofReal (hH.trans (le_of_eq ?_))
        congr 1
        rw [hε2, hc]
        field_simp
        ring


-- The gap of an arm to the winner `a`: `p_{aj} - 1/2`, and `0` for `a`.
private noncomputable def gap {K : ℕ} (a : Fin K) (q : Fin K → ℝ) (j : Fin K) : ℝ :=
  if j = a then 0 else q j - 1 / 2

-- The smaller of the nonzero gaps of two arms.
private noncomputable def pairGap {K : ℕ} (a : Fin K) (q : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if i = a then gap a q j else if j = a then gap a q i else min (gap a q i) (gap a q j)

-- The hypotheses on one run of the algorithm, for one outcome.
private structure Run {K : ℕ} (a : Fin K) (q : Fin K → ℝ) (α : ℝ) (x : Fin K → ℕ → ℝ)
    (c d : ℕ → Fin K) (N : ℕ → Fin K → Fin K → ℕ) (w u : ℕ → Fin K → Fin K → ℝ) : Prop where
  N_one : ∀ i j, N 1 i j = 0
  N_succ : ∀ t ≥ 1, ∀ i j, i ≠ j → N (t + 1) i j =
    N t i j + if (c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i) then 1 else 0
  w_win : ∀ t ≥ 1, ∀ j, j ≠ a → w t a j = ∑ r ∈ range (N t a j), x j r
  w_sum : ∀ t ≥ 1, ∀ i j, i ≠ j → w t i j + w t j i = N t i j
  u_eq : ∀ t ≥ 1, ∀ i j, i ≠ j → 0 < N t i j →
    u t i j = w t i j / N t i j + √(α * Real.log t / N t i j)
  u_zero : ∀ t ≥ 1, ∀ j, j ≠ a → N t a j = 0 → q j ≤ u t a j
  u_self : ∀ t ≥ 1, ∀ i, u t i i = 1 / 2
  champ : ∀ t ≥ 1, (∃ k, ∀ j, 1 / 2 ≤ u t k j) → ∀ j, 1 / 2 ≤ u t (c t) j
  chall : ∀ t ≥ 1, ∀ j, u t j (c t) ≤ u t (d t) (c t)

section Gaps

variable {K : ℕ} {a : Fin K} {q : Fin K → ℝ}

private theorem gap_nonneg (hq : ∀ j, j ≠ a → 1 / 2 < q j) (j : Fin K) : 0 ≤ gap a q j := by
  unfold gap
  split_ifs with h
  · exact le_rfl
  · linarith [hq j h]

private theorem gap_pos (hq : ∀ j, j ≠ a → 1 / 2 < q j) {j : Fin K} (hj : j ≠ a) :
    0 < gap a q j := by
  simp only [gap, hj, ↓reduceIte]
  linarith [hq j hj]

private theorem gap_le_half (hq1 : ∀ j, j ≠ a → q j ≤ 1) (j : Fin K) : gap a q j ≤ 1 / 2 := by
  unfold gap
  split_ifs with h
  · norm_num
  · linarith [hq1 j h]

private theorem pairGap_symm (i j : Fin K) : pairGap a q i j = pairGap a q j i := by
  unfold pairGap
  by_cases hi : i = a <;> by_cases hj : j = a
  · subst hi; subst hj; rfl
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj, min_comm]

private theorem pairGap_pos (hq : ∀ j, j ≠ a → 1 / 2 < q j) {i j : Fin K} (hij : i ≠ j) :
    0 < pairGap a q i j := by
  unfold pairGap
  by_cases hi : i = a
  · simp only [hi, ↓reduceIte]
    exact gap_pos hq (fun h => hij (hi.trans h.symm))
  · by_cases hj : j = a
    · simp only [hi, hj, ↓reduceIte]; exact gap_pos hq hi
    · simp only [hi, hj, ↓reduceIte]; exact lt_min (gap_pos hq hi) (gap_pos hq hj)

private theorem pairGap_le_gap {i j : Fin K} (hi : i ≠ a) : pairGap a q i j ≤ gap a q i := by
  unfold pairGap
  by_cases hj : j = a
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]; exact min_le_left _ _

private theorem pairGap_le_half (hq1 : ∀ j, j ≠ a → q j ≤ 1) (i j : Fin K) :
    pairGap a q i j ≤ 1 / 2 := by
  unfold pairGap
  split_ifs
  · exact gap_le_half hq1 j
  · exact gap_le_half hq1 i
  · exact (min_le_left _ _).trans (gap_le_half hq1 i)

-- A symmetric nonnegative quantity of the compared pair is one term of the sum over pairs.
private theorem le_sum_pairs (c d : Fin K) (hcd : c ≠ d) (f : Fin K → Fin K → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hfs : ∀ i j, f i j = f j i) :
    f c d ≤ ∑ i, ∑ j ∈ Ioi i, if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then f i j else 0 := by
  have hnn : ∀ i j, 0 ≤ if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then f i j else 0 := by
    intro i j; split_ifs; exacts [hf i j, le_rfl]
  have hsum : ∀ i j, i < j → (if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then f i j else 0) ≤
      ∑ i, ∑ j ∈ Ioi i, if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then f i j else 0 := by
    intro i j hij
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ j ∈ Ioi i,
      if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then f i j else 0)
      (fun i _ => sum_nonneg fun j _ => hnn i j) (mem_univ i))
    exact single_le_sum (f := fun j => if (c = i ∧ d = j) ∨ (c = j ∧ d = i) then f i j else 0)
      (fun j _ => hnn i j) (mem_Ioi.2 hij)
  rcases lt_or_gt_of_ne hcd with h | h
  · refine le_trans (le_of_eq ?_) (hsum c d h)
    simp
  · refine le_trans (le_of_eq ?_) (hsum d c h)
    simp [hfs c d]

end Gaps

section Run

variable {K : ℕ} {a : Fin K} {q : Fin K → ℝ} {α : ℝ} {x : Fin K → ℕ → ℝ} {c d : ℕ → Fin K}
  {N : ℕ → Fin K → Fin K → ℕ} {w u : ℕ → Fin K → Fin K → ℝ}

-- The numbers of comparisons are symmetric.
private theorem Run.N_symm (hr : Run a q α x c d N w u) {t : ℕ} (ht : 1 ≤ t) (i j : Fin K) :
    N t i j = N t j i := by
  induction t, ht using Nat.le_induction with
  | base => rw [hr.N_one, hr.N_one]
  | succ t ht ih =>
    by_cases hij : i = j
    · rw [hij]
    · rw [hr.N_succ t ht i j hij, hr.N_succ t ht j i (Ne.symm hij), ih]
      congr 1
      simp only [or_comm]

-- Before round `t`, two distinct arms were compared at most `t - 1` times.
private theorem Run.N_le (hr : Run a q α x c d N w u) {t : ℕ} (ht : 1 ≤ t) {i j : Fin K}
    (hij : i ≠ j) : N t i j ≤ t - 1 := by
  induction t, ht using Nat.le_induction with
  | base => rw [hr.N_one]
  | succ t ht ih =>
    rw [hr.N_succ t ht i j hij]
    split_ifs <;> omega

-- The numbers of comparisons do not decrease, and increase at each comparison of the pair.
private theorem Run.N_mono (hr : Run a q α x c d N w u) {t t' : ℕ} (ht : 1 ≤ t) (htt' : t ≤ t')
    {i j : Fin K} (hij : i ≠ j) : N t i j ≤ N t' i j := by
  induction t', htt' using Nat.le_induction with
  | base => exact le_rfl
  | succ t' ht' ih =>
    rw [hr.N_succ t' (ht.trans ht') i j hij]
    omega

-- Counting: rounds at which the pair `{i, j}` is compared, each with at most `X` earlier
-- comparisons of the pair, are at most `X + 1`.
private theorem Run.card_le (hr : Run a q α x c d N w u) {i j : Fin K} (hij : i ≠ j)
    (S : Finset ℕ) {X : ℝ} (hX : 0 ≤ X)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ ((c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i)) ∧ (N t i j : ℝ) ≤ X) :
    (S.card : ℝ) ≤ X + 1 := by
  -- At a comparison of the pair the count increases strictly.
  have hlt : ∀ t ∈ S, ∀ t', t < t' → N t i j < N t' i j := by
    intro t ht t' h
    have h1 := hr.N_succ t (hS t ht).1 i j hij
    simp only [(hS t ht).2.1, ↓reduceIte] at h1
    have h2 := hr.N_mono (show 1 ≤ t + 1 by omega) (show t + 1 ≤ t' by omega) hij
    omega
  have hinj : Set.InjOn (fun t => N t i j) S := by
    intro t ht t' ht' he
    simp only at he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd he (hlt t ht t' h).ne
    · exact absurd he (hlt t' ht' t h).ne'
  have hsub : S.image (fun t => N t i j) ⊆ range (⌊X⌋₊ + 1) := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hS t ht).2.2))
  have h1 : S.card ≤ ⌊X⌋₊ + 1 := by
    rw [← card_image_of_injOn hinj]
    simpa using card_le_card hsub
  calc (S.card : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ X + 1 := by push_cast; linarith [Nat.floor_le hX]

-- A good round: every mean of comparisons with the winner is at least its lower confidence bound.
private def Good (a : Fin K) (q : Fin K → ℝ) (α : ℝ) (N : ℕ → Fin K → Fin K → ℕ)
    (w : ℕ → Fin K → Fin K → ℝ) (t : ℕ) : Prop :=
  ∀ j, j ≠ a → 0 < N t a j → q j - √(α * Real.log t / N t a j) ≤ w t a j / N t a j

-- In a good round the upper bounds of the winner are at least its means.
private theorem Run.q_le_u (hr : Run a q α x c d N w u) {t : ℕ} (ht : 1 ≤ t)
    (hg : Good a q α N w t) {j : Fin K} (hj : j ≠ a) : q j ≤ u t a j := by
  by_cases hN : N t a j = 0
  · exact hr.u_zero t ht j hj hN
  · rw [hr.u_eq t ht a j (Ne.symm hj) (Nat.pos_of_ne_zero hN)]
    linarith [hg j hj (Nat.pos_of_ne_zero hN)]

-- In a good round the winner is plausible.
private theorem Run.plausible (hr : Run a q α x c d N w u) (hq : ∀ j, j ≠ a → 1 / 2 < q j)
    {t : ℕ} (ht : 1 ≤ t) (hg : Good a q α N w t) (j : Fin K) : 1 / 2 ≤ u t a j := by
  by_cases hj : j = a
  · rw [hj, hr.u_self t ht]
  · exact (hq j hj).le.trans (hr.q_le_u ht hg hj)

-- In a good round, an arm compared with itself is the winner.
private theorem Run.eq_of_eq (hr : Run a q α x c d N w u) (hq : ∀ j, j ≠ a → 1 / 2 < q j)
    {t : ℕ} (ht : 1 ≤ t) (hg : Good a q α N w t) (hcd : c t = d t) : c t = a := by
  by_contra hca
  have h1 := hr.q_le_u ht hg hca
  have h2 := hr.chall t ht a
  rw [← hcd, hr.u_self t ht] at h2
  linarith [hq (c t) hca]

-- In a good round, the number of earlier comparisons of the compared pair is at most
-- `4 α ln t` divided by the square of its smaller nonzero gap.
private theorem Run.pair_le (hr : Run a q α x c d N w u) (hq : ∀ j, j ≠ a → 1 / 2 < q j)
    (hα : 0 ≤ α) {t : ℕ} (ht : 1 ≤ t) (hg : Good a q α N w t) (hcd : c t ≠ d t) :
    (N t (c t) (d t) : ℝ) ≤ 4 * α * Real.log t / pairGap a q (c t) (d t) ^ 2 := by
  have hL : 0 ≤ α * Real.log t := mul_nonneg hα (Real.log_nonneg (by exact_mod_cast ht))
  -- From `Δ / 2 ≤ √(L / n)` to `n ≤ 4 L / Δ²`.
  have key : ∀ {n : ℕ} {Δ : ℝ}, 0 < n → 0 < Δ → Δ / 2 ≤ √(α * Real.log t / n) →
      (n : ℝ) ≤ 4 * α * Real.log t / Δ ^ 2 := by
    intro n Δ hn hΔ h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := (Real.le_sqrt (by positivity) (by positivity)).1 h
    rw [le_div_iff₀ hn'] at h2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  by_cases hca : c t = a
  · have hj : d t ≠ a := fun h => hcd (hca.trans h.symm)
    have hpg : pairGap a q (c t) (d t) = q (d t) - 1 / 2 := by
      simp [pairGap, gap, hj, hca]
    rw [hpg]
    rcases Nat.eq_zero_or_pos (N t (c t) (d t)) with hN | hN
    · rw [hN, Nat.cast_zero]; positivity
    · refine key hN (by linarith [hq (d t) hj]) ?_
      have h1 := hr.chall t ht a
      rw [hca, hr.u_self t ht] at h1
      rw [hca] at hN ⊢
      have hsym := hr.N_symm ht a (d t)
      have hu := hr.u_eq t ht (d t) a hj (by rw [← hsym]; exact hN)
      have hw := hr.w_sum t ht a (d t) (Ne.symm hj)
      have hgj := hg (d t) hj hN
      rw [hu, ← hsym] at h1
      have hn' : (0 : ℝ) < N t a (d t) := by exact_mod_cast hN
      have : w t (d t) a / N t a (d t) = 1 - w t a (d t) / N t a (d t) := by
        field_simp
        linarith
      linarith
  · rcases Nat.eq_zero_or_pos (N t (c t) (d t)) with hN | hN
    · rw [hN, Nat.cast_zero]
      have := pairGap_pos (a := a) (q := q) hq hcd
      positivity
    · have hpos := pairGap_pos (a := a) (q := q) hq hcd
      have hle : pairGap a q (c t) (d t) ≤ q (c t) - 1 / 2 := by
        have := pairGap_le_gap (a := a) (q := q) (j := d t) hca
        simpa [gap, hca] using this
      have hgi : 0 < q (c t) - 1 / 2 := by linarith [hq (c t) hca]
      calc (N t (c t) (d t) : ℝ) ≤ 4 * α * Real.log t / (q (c t) - 1 / 2) ^ 2 := by
            refine key hN hgi ?_
            have h1 := hr.champ t ht ⟨a, hr.plausible hq ht hg⟩ (d t)
            have h2 := hr.chall t ht a
            have h3 := hr.q_le_u ht hg hca
            have hsym := hr.N_symm ht (c t) (d t)
            have hu1 := hr.u_eq t ht (c t) (d t) hcd hN
            have hu2 := hr.u_eq t ht (d t) (c t) (Ne.symm hcd) (by rw [← hsym]; exact hN)
            have hw := hr.w_sum t ht (c t) (d t) hcd
            rw [hu1] at h1
            rw [hu2, ← hsym] at h2
            have hn' : (0 : ℝ) < N t (c t) (d t) := by exact_mod_cast hN
            have : w t (c t) (d t) / N t (c t) (d t) + w t (d t) (c t) / N t (c t) (d t) = 1 := by
              rw [← add_div, hw, div_self hn'.ne']
            linarith
        _ ≤ 4 * α * Real.log t / pairGap a q (c t) (d t) ^ 2 := by
            gcongr

-- In a round where `i < j` are compared, the earlier comparisons of `i` and `j` are bounded.
private theorem Run.pair_le' (hr : Run a q α x c d N w u) (hq : ∀ j, j ≠ a → 1 / 2 < q j)
    (hα : 0 ≤ α) {t : ℕ} (ht : 1 ≤ t) (hg : Good a q α N w t) {i j : Fin K} (hij : i ≠ j)
    (hp : (c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i)) {y : ℝ} (hty : (t : ℝ) ≤ y) :
    (N t i j : ℝ) ≤ 4 * α * Real.log y / pairGap a q i j ^ 2 := by
  have hcd : c t ≠ d t := by rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
  have h := hr.pair_le hq hα ht hg hcd
  have hN : N t (c t) (d t) = N t i j ∧ pairGap a q (c t) (d t) = pairGap a q i j := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
    · rw [h1, h2]; exact ⟨hr.N_symm ht j i, pairGap_symm j i⟩
  rw [hN.1, hN.2] at h
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hpos := pairGap_pos (a := a) (q := q) hq hij
  refine h.trans ?_
  gcongr

open Classical in
-- The regret of `n` rounds: the bad rounds, and for each pair the comparisons in good rounds.
private theorem Run.regret_le (hr : Run a q α x c d N w u) (hq : ∀ j, j ≠ a → 1 / 2 < q j)
    (hα : 0 ≤ α) {M : ℝ} (hM : ∀ j, gap a q j ≤ M) (n : ℕ) :
    ∑ t ∈ Icc 1 n, (gap a q (c t) + gap a q (d t)) / 2 ≤
      M * ((Icc 1 n).filter (fun t => ¬ Good a q α N w t)).card +
      ∑ i, ∑ j ∈ Ioi i, (gap a q i + gap a q j) / 2 *
        (4 * α * Real.log n / pairGap a q i j ^ 2 + 1) := by
  classical
  set r : ℕ → ℝ := fun t => (gap a q (c t) + gap a q (d t)) / 2
  set f : Fin K → Fin K → ℝ := fun i j => (gap a q i + gap a q j) / 2
  have hf : ∀ i j, 0 ≤ f i j := fun i j => by
    have := gap_nonneg hq i; have := gap_nonneg hq j; simp only [f]; positivity
  set G := (Icc 1 n).filter (fun t => Good a q α N w t)
  rw [← sum_filter_not_add_sum_filter (Icc 1 n) (fun t => Good a q α N w t)]
  refine add_le_add ?_ ?_
  · calc ∑ t ∈ (Icc 1 n).filter (fun t => ¬ Good a q α N w t), r t
        ≤ ∑ t ∈ (Icc 1 n).filter (fun t => ¬ Good a q α N w t), M :=
          sum_le_sum fun t _ => by simp only [r]; linarith [hM (c t), hM (d t)]
      _ = M * ((Icc 1 n).filter (fun t => ¬ Good a q α N w t)).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
  · calc ∑ t ∈ G, r t
        ≤ ∑ t ∈ G, ∑ i, ∑ j ∈ Ioi i,
            if (c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i) then f i j else 0 := by
          refine sum_le_sum fun t ht => ?_
          obtain ⟨ht1, htg⟩ := mem_filter.1 ht
          have ht1 : 1 ≤ t := (mem_Icc.1 ht1).1
          by_cases hcd : c t = d t
          · have hca := hr.eq_of_eq hq ht1 htg hcd
            have : r t = 0 := by simp only [r]; rw [← hcd, hca]; simp [gap]
            rw [this]
            exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs; exacts [hf i j, le_rfl]
          · exact le_sum_pairs (c t) (d t) hcd f hf (fun i j => by simp only [f]; ring)
      _ = ∑ i, ∑ j ∈ Ioi i, f i j *
            (G.filter (fun t => (c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i))).card := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (mem_Ioi.1 hj).ne
          refine mul_le_mul_of_nonneg_left ?_ (hf i j)
          have hpos := pairGap_pos (a := a) (q := q) hq hij
          refine hr.card_le hij _ (by
            have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
            positivity) fun t ht => ?_
          obtain ⟨ht1, htp⟩ := mem_filter.1 ht
          obtain ⟨ht1, htg⟩ := mem_filter.1 ht1
          have htn := mem_Icc.1 ht1
          exact ⟨htn.1, htp, hr.pair_le' hq hα htn.1 htg hij htp (by exact_mod_cast htn.2)⟩

-- `x ≤ D ln (T + x) + P` with `P ≤ D` and `D = 0` or `D ≥ 1` gives `x ≤ T + 2 D ln (2 D)`.
private theorem le_of_le_log {x T D P : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hPD : P ≤ D)
    (hD : (D = 0 ∧ P = 0) ∨ 1 ≤ D) (h : x ≤ D * Real.log (T + x) + P) :
    x ≤ T + 2 * D * Real.log (2 * D) := by
  rcases hD with ⟨hD, hP⟩ | hD
  · subst hD hP; simp at h ⊢; linarith
  · have hlog2 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
    rcases eq_or_lt_of_le (add_nonneg hT hx) with hy | hy
    · have : x = 0 := by linarith
      rw [this]; positivity
    · have h1 : Real.log (T + x) ≤ (T + x) / (2 * D) - 1 + Real.log (2 * D) := by
        have := Real.log_le_sub_one_of_pos (show 0 < (T + x) / (2 * D) by positivity)
        rw [Real.log_div hy.ne' (by positivity)] at this
        linarith
      have h2 : D * Real.log (T + x) ≤ (T + x) / 2 - D + D * Real.log (2 * D) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D by linarith)
        have e : D * ((T + x) / (2 * D) - 1 + Real.log (2 * D)) =
            (T + x) / 2 - D + D * Real.log (2 * D) := by field_simp
        linarith
      linarith

open Classical in
-- The regret of `n` rounds when the champion is kept while plausible and every round after
-- `T₀` is good.
private theorem Run.regret_le_of_keep (hr : Run a q α x c d N w u)
    (hq : ∀ j, j ≠ a → 1 / 2 < q j) (hq1 : ∀ j, j ≠ a → q j ≤ 1) (hα : 1 / 16 ≤ α)
    (hkeep : ∀ t ≥ 1, (∀ j, 1 / 2 ≤ u (t + 1) (c t) j) → c (t + 1) = c t)
    {M : ℝ} (hM : ∀ j, gap a q j ≤ M) {T₀ : ℕ} (hT₀ : ∀ t, T₀ < t → Good a q α N w t)
    (n : ℕ) :
    ∑ t ∈ Icc 1 n, (gap a q (c t) + gap a q (d t)) / 2 ≤
      ∑ j ∈ univ.erase a, (2 * α * Real.log n / gap a q j + gap a q j / 2) +
      2 * M * (T₀ + (∑ i, ∑ j ∈ Ioi i, 4 * α / pairGap a q i j ^ 2) *
        Real.log (2 * ∑ i, ∑ j ∈ Ioi i, 4 * α / pairGap a q i j ^ 2)) := by
  have hα0 : 0 ≤ α := by linarith
  set r : ℕ → ℝ := fun t => (gap a q (c t) + gap a q (d t)) / 2
  set D := ∑ i, ∑ j ∈ Ioi i, 4 * α / pairGap a q i j ^ 2
  set P : ℝ := ∑ i : Fin K, ∑ j ∈ Ioi i, (1 : ℝ)
  have hM0 : 0 ≤ M := (gap_nonneg hq a).trans (hM a)
  have hr0 : ∀ t, 0 ≤ r t := fun t => by
    have := gap_nonneg hq (c t); have := gap_nonneg hq (d t); simp only [r]; positivity
  have hrM : ∀ t, r t ≤ M := fun t => by simp only [r]; linarith [hM (c t), hM (d t)]
  -- Each pair term of `D` is at least `1`.
  have hterm : ∀ i j, i ≠ j → 1 ≤ 4 * α / pairGap a q i j ^ 2 := by
    intro i j hij
    have hpos := pairGap_pos (a := a) (q := q) hq hij
    have hle := pairGap_le_half (a := a) (q := q) hq1 i j
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hPD : P ≤ D := sum_le_sum fun i _ => sum_le_sum fun j hj => hterm i j (mem_Ioi.1 hj).ne
  have hD : (D = 0 ∧ P = 0) ∨ 1 ≤ D := by
    by_cases h : ∃ i j : Fin K, i < j
    · right
      obtain ⟨i, j, hij⟩ := h
      have hnn : ∀ i, ∀ j ∈ Ioi i, 0 ≤ 4 * α / pairGap a q i j ^ 2 := fun i j _ => by positivity
      calc (1 : ℝ) ≤ 4 * α / pairGap a q i j ^ 2 := hterm i j hij.ne
        _ ≤ ∑ j ∈ Ioi i, 4 * α / pairGap a q i j ^ 2 :=
            single_le_sum (hnn i) (mem_Ioi.2 hij)
        _ ≤ D := single_le_sum (f := fun i => ∑ j ∈ Ioi i, 4 * α / pairGap a q i j ^ 2)
            (fun i _ => sum_nonneg (hnn i)) (mem_univ i)
    · left
      push Not at h
      have he : ∀ i : Fin K, Ioi i = ∅ := fun i =>
        eq_empty_of_forall_notMem fun j hj => absurd (mem_Ioi.1 hj) (not_lt.2 (h i j))
      exact ⟨by simp [D, he], by simp [P, he]⟩
  -- Once the winner is champion after `T₀`, it stays champion.
  have hstay : ∀ t, T₀ < t → c t = a → ∀ t', t ≤ t' → c t' = a := by
    intro t ht hca t' htt'
    induction t', htt' using Nat.le_induction with
    | base => exact hca
    | succ t' ht' ih =>
      rw [hkeep t' (by omega) (by rw [ih]; exact hr.plausible hq (by omega) (hT₀ _ (by omega))),
        ih]
  set A₁ := (Icc 1 n).filter (fun t => t ≤ T₀)
  set B := (Icc 1 n).filter (fun t => ¬ t ≤ T₀)
  set A₂ := B.filter (fun t => c t ≠ a)
  set A₃ := B.filter (fun t => ¬ c t ≠ a)
  have hsplit : ∑ t ∈ Icc 1 n, r t = ∑ t ∈ A₁, r t + (∑ t ∈ A₂, r t + ∑ t ∈ A₃, r t) := by
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  -- The rounds up to `T₀`.
  have h1 : ∑ t ∈ A₁, r t ≤ M * T₀ := by
    calc ∑ t ∈ A₁, r t ≤ ∑ t ∈ A₁, M := sum_le_sum fun t _ => hrM t
      _ = M * A₁.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ M * T₀ := by
          gcongr
          have : A₁ ⊆ Icc 1 T₀ := fun t ht => by
            simp only [A₁, mem_filter, mem_Icc] at ht ⊢; omega
          have := card_le_card this
          simp only [Nat.card_Icc, add_tsub_cancel_right] at this
          exact_mod_cast this
  -- The rounds after `T₀` with another champion: at most `T₀ + 2 D ln (2 D)`.
  have h2 : ∑ t ∈ A₂, r t ≤ M * (T₀ + 2 * D * Real.log (2 * D)) := by
    set y := A₂.card
    have hmem : ∀ t ∈ A₂, 1 ≤ t ∧ T₀ < t ∧ t ≤ n ∧ c t ≠ a := fun t ht => by
      simp only [A₂, B, mem_filter, mem_Icc] at ht; omega
    -- Every round of `A₂` is at most `T₀ + y`.
    have hle : ∀ t ∈ A₂, t ≤ T₀ + y := by
      intro t ht
      have hsub : Ioc T₀ t ⊆ A₂ := by
        intro t' ht'
        obtain ⟨h1', h2', h3', h4'⟩ := hmem t ht
        simp only [mem_Ioc] at ht'
        simp only [A₂, B, mem_filter, mem_Icc]
        refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, fun hca => h4' ?_⟩
        exact hstay t' ht'.1 hca t ht'.2
      have := card_le_card hsub
      simp only [Nat.card_Ioc] at this
      omega
    have hcount : (y : ℝ) ≤ D * Real.log (T₀ + y) + P := by
      have hcd : ∀ t ∈ A₂, c t ≠ d t := fun t ht hcd =>
        (hmem t ht).2.2.2 (hr.eq_of_eq hq (hmem t ht).1 (hT₀ t (hmem t ht).2.1) hcd)
      calc (y : ℝ) = ∑ t ∈ A₂, (1 : ℝ) := by simp [y]
        _ ≤ ∑ t ∈ A₂, ∑ i, ∑ j ∈ Ioi i,
              if (c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i) then (1 : ℝ) else 0 :=
            sum_le_sum fun t ht => le_sum_pairs (c t) (d t) (hcd t ht) (fun _ _ => 1)
              (fun _ _ => zero_le_one) (fun _ _ => rfl)
        _ = ∑ i, ∑ j ∈ Ioi i,
              ((A₂.filter (fun t => (c t = i ∧ d t = j) ∨ (c t = j ∧ d t = i))).card : ℝ) := by
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i, ∑ j ∈ Ioi i, (4 * α * Real.log (T₀ + y) / pairGap a q i j ^ 2 + 1) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
            have hij : i ≠ j := (mem_Ioi.1 hj).ne
            have hpos := pairGap_pos (a := a) (q := q) hq hij
            have hlog : 0 ≤ Real.log ((T₀ : ℝ) + y) := by
              rw [← Nat.cast_add]; exact Real.log_natCast_nonneg _
            exact hr.card_le hij _ (by positivity) fun t ht => by
              obtain ⟨ht2, htp⟩ := mem_filter.1 ht
              have hm := hmem t ht2
              exact ⟨hm.1, htp, hr.pair_le' hq hα0 hm.1 (hT₀ t hm.2.1) hij htp
                (by exact_mod_cast hle t ht2)⟩
        _ = D * Real.log (T₀ + y) + P := by
            simp only [D, P, sum_add_distrib, sum_mul]
            congr 1
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have hy := le_of_le_log (Nat.cast_nonneg y) (Nat.cast_nonneg T₀) hPD hD hcount
    calc ∑ t ∈ A₂, r t ≤ ∑ t ∈ A₂, M := sum_le_sum fun t _ => hrM t
      _ = M * y := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ M * (T₀ + 2 * D * Real.log (2 * D)) := mul_le_mul_of_nonneg_left hy hM0
  -- The rounds after `T₀` with the winner as champion.
  have h3 : ∑ t ∈ A₃, r t ≤
      ∑ j ∈ univ.erase a, (2 * α * Real.log n / gap a q j + gap a q j / 2) := by
    have hmem : ∀ t ∈ A₃, 1 ≤ t ∧ T₀ < t ∧ t ≤ n ∧ c t = a := fun t ht => by
      simp only [A₃, B, mem_filter, mem_Icc, not_not] at ht; omega
    calc ∑ t ∈ A₃, r t = ∑ t ∈ A₃, gap a q (d t) / 2 := sum_congr rfl fun t ht => by
          simp only [r, (hmem t ht).2.2.2, gap, ↓reduceIte, zero_add]
      _ = ∑ j, ∑ t ∈ A₃.filter (fun t => d t = j), gap a q j / 2 := by
          rw [← sum_fiberwise A₃ d (fun t => gap a q (d t) / 2)]
          refine sum_congr rfl fun j _ => sum_congr rfl fun t ht => ?_
          rw [(mem_filter.1 ht).2]
      _ = ∑ j, gap a q j / 2 * (A₃.filter (fun t => d t = j)).card := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ j ∈ univ.erase a, gap a q j / 2 * (A₃.filter (fun t => d t = j)).card := by
          rw [sum_erase]
          simp [gap]
      _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          have hja : j ≠ a := ne_of_mem_erase hj
          have hg := gap_pos hq hja
          have hcard : ((A₃.filter (fun t => d t = j)).card : ℝ) ≤
              4 * α * Real.log n / gap a q j ^ 2 + 1 := by
            have hpg : pairGap a q a j = gap a q j := by simp [pairGap]
            rw [← hpg]
            refine hr.card_le (Ne.symm hja) _ (by
              have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
              have := pairGap_pos (a := a) (q := q) hq (Ne.symm hja)
              positivity) fun t ht => ?_
            obtain ⟨ht2, htd⟩ := mem_filter.1 ht
            have hm := hmem t ht2
            have htp : (c t = a ∧ d t = j) ∨ (c t = j ∧ d t = a) := Or.inl ⟨hm.2.2.2, htd⟩
            exact ⟨hm.1, htp, hr.pair_le' hq hα0 hm.1 (hT₀ t hm.2.1) (Ne.symm hja) htp
              (by exact_mod_cast hm.2.2.1)⟩
          calc gap a q j / 2 * ((A₃.filter (fun t => d t = j)).card : ℝ)
              ≤ gap a q j / 2 * (4 * α * Real.log n / gap a q j ^ 2 + 1) :=
                mul_le_mul_of_nonneg_left hcard (by positivity)
            _ = 2 * α * Real.log n / gap a q j + gap a q j / 2 := by
                field_simp
                ring
  rw [hsplit]
  linarith

end Run


section Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

-- The bad events are measurable.
private theorem measurableSet_bad {K : ℕ} (a : Fin K) (q : Fin K → ℝ) (α : ℝ)
    (ξ : Fin K → ℕ → Ω → ℝ) (hξm : ∀ j, j ≠ a → ∀ r, Measurable (ξ j r)) (t : ℕ) :
    MeasurableSet {ω | ∃ j, j ≠ a ∧ ∃ s ∈ Ico 1 t,
      (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} := by
  have e : {ω | ∃ j, j ≠ a ∧ ∃ s ∈ Ico 1 t,
      (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} =
      ⋃ j : Fin K, ⋃ (_ : j ≠ a), ⋃ s ∈ Ico 1 t,
        {ω | (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [e]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
    MeasurableSet.biUnion (Set.to_countable _) fun s _ => measurableSet_lt ?_ measurable_const
  exact (Finset.measurable_sum _ fun r _ => hξm j hj r).div_const _

-- Hoeffding's inequality for one arm `j ≠ a`, `s ≥ 1` comparisons and the round `t ≥ 1`.
private theorem measure_mean_lt_le' [IsProbabilityMeasure μ] {K : ℕ} {a : Fin K}
    {q : Fin K → ℝ} {α : ℝ} (hα : 0 ≤ α) {ξ : Fin K → ℕ → Ω → ℝ}
    (hξm : ∀ j, j ≠ a → ∀ r, Measurable (ξ j r))
    (hξ01 : ∀ j, j ≠ a → ∀ r, ∀ᵐ ω ∂μ, ξ j r ω ∈ Set.Icc (0 : ℝ) 1)
    (hξind : ∀ j, j ≠ a → iIndepFun (ξ j) μ)
    (hξmean : ∀ j, j ≠ a → ∀ r, ∫ ω, ξ j r ω ∂μ = q j) {j : Fin K} (hj : j ≠ a) {s : ℕ}
    (hs : 1 ≤ s) {t : ℕ} (ht : 1 ≤ t) :
    μ {ω | (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} ≤
      ENNReal.ofReal ((t : ℝ) ^ (-(2 * α))) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  refine (measure_mean_lt_le (hξm j hj) (hξ01 j hj) (hξind j hj) (hξmean j hj) hs
    (mul_nonneg hα (Real.log_nonneg (by exact_mod_cast ht)))).trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos ht0]
  congr 2
  ring

/-- **The regret of relative upper confidence bounds is logarithmic in every pair of arms, up to a
number of bad rounds with finite expectation.** Let $K \ge 1$ arms be compared in pairs, let $a$ be
one of them, and for every other arm $j$ let $1/2 < p_j$. On a probability space, for every arm
$j \ne a$ let $\xi_{j,1}, \xi_{j,2}, \dots$ be independent random variables with values in $[0, 1]$
almost surely and mean $p_j$: the outcomes of the successive comparisons of $a$ with $j$. Let
$\alpha > 1$. For every outcome, a run is given by arms $c_t$ (the champion) and $d_t$ (the
challenger), natural numbers $N_t(i, j)$ (the comparisons of $i$ and $j$ before round $t$) and real
numbers $w_t(i, j)$ (the wins of $i$ over $j$) and $u_t(i, j)$ (the upper bounds), for rounds
$t \ge 1$ and arms $i, j$, such that $N_1(i, j) = 0$ for all arms $i, j$ and, for every round
$t \ge 1$:

1. for $i \ne j$, $N_{t+1}(i, j)$ is $N_t(i, j) + 1$ if $\{c_t, d_t\} = \{i, j\}$ and
   $N_t(i, j)$ otherwise;
2. $w_t(a, j) = \xi_{j,1} + \dots + \xi_{j, N_t(a, j)}$ for $j \ne a$, and
   $w_t(i, j) + w_t(j, i) = N_t(i, j)$ for $i \ne j$;
3. $u_t(i, i) = 1/2$; $u_t(i, j) = w_t(i, j) / N_t(i, j) + \sqrt{\alpha \ln t / N_t(i, j)}$ if
   $i \ne j$ and $N_t(i, j) > 0$; and $u_t(a, j) \ge p_j$ if $j \ne a$ and $N_t(a, j) = 0$;
4. if some arm $k$ has $u_t(k, j) \ge 1/2$ for every arm $j$, then so has $c_t$; and
   $u_t(j, c_t) \le u_t(d_t, c_t)$ for every arm $j$.

Let $\Delta_a = 0$, $\Delta_j = p_j - 1/2$ for $j \ne a$ and $\Delta_{\max} = \max_j \Delta_j$; for
$i \ne j$ let $m_{ij}$ be the smaller of the nonzero numbers among $\Delta_i$ and $\Delta_j$. The
regret after $n$ rounds is $R_n = \sum_{t=1}^n (\Delta_{c_t} + \Delta_{d_t}) / 2$. Let $B$ be the
number of rounds $t \ge 1$ at which, for some arm $j \ne a$ and some $1 \le s < t$, the mean of
$\xi_{j,1}, \dots, \xi_{j,s}$ is below $p_j - \sqrt{\alpha \ln t / s}$. With $C_n = \sum_{i < j}
\frac{\Delta_i + \Delta_j}{2} \big(\frac{4 \alpha \ln n}{m_{ij}^2} + 1\big)$:

1. $B$ is a random variable with values in $[0, \infty]$ and $E B \le (K - 1) / (2 (\alpha - 1))$;
2. for every outcome and every $n$, $R_n \le \Delta_{\max} B + C_n$;
3. for every $n$, the expectation of $R_n$ (its lower integral if $R_n$ is not measurable) is at
   most $\Delta_{\max} (K - 1) / (2 (\alpha - 1)) + C_n$.

Source: [M. Zoghi, S. Whiteson, R. Munos and M. de Rijke, *Relative upper confidence bound for the
K-armed dueling bandit problem*, Proceedings of the 31st International Conference on Machine
Learning, PMLR 32(2), 10–18, 2014][zoghi2014relative] (read: Algorithm 1, p. 12, Lemma 1, p. 13,
Table 1 and Proposition 2, p. 14, and its proof, pp. 14–15), by the argument of the proof of their
Proposition 2 in a round where the confidence bounds hold: an arm other than $a$ is not compared
with itself, and if the champion is $i \ne a$ and the challenger $j \ne i$, this pair has had at
most $4 \alpha \ln t / \Delta_i^2$ comparisons. When the champion is $a$ itself, the case of that
proof gives only $u_t(a, j) + u_t(j, a) - 1 \ge \Delta_a = 0$; the bound
$4 \alpha \ln t / \Delta_j^2$ for these rounds is derived here, from the lower confidence bound of
the comparisons of $a$ with $j$. There the outcomes of all pairs are random and the confidence
intervals of all pairs are used. Also derived here: the outcomes between two arms other than $a$ are
arbitrary, only the lower confidence bounds of the comparisons with $a$ are used, and the bound
holds on every outcome for all $n$ with one random variable $B$. -/
theorem relativeUCB_regret_le [IsProbabilityMeasure μ] {K : ℕ} (a : Fin K) (q : Fin K → ℝ)
    (hq : ∀ j, j ≠ a → 1 / 2 < q j) {α : ℝ} (hα : 1 < α) (ξ : Fin K → ℕ → Ω → ℝ)
    (hξm : ∀ j, j ≠ a → ∀ r, Measurable (ξ j r))
    (hξ01 : ∀ j, j ≠ a → ∀ r, ∀ᵐ ω ∂μ, ξ j r ω ∈ Set.Icc (0 : ℝ) 1)
    (hξind : ∀ j, j ≠ a → iIndepFun (ξ j) μ)
    (hξmean : ∀ j, j ≠ a → ∀ r, ∫ ω, ξ j r ω ∂μ = q j)
    (c d : Ω → ℕ → Fin K) (N : Ω → ℕ → Fin K → Fin K → ℕ) (w u : Ω → ℕ → Fin K → Fin K → ℝ)
    (hN1 : ∀ ω i j, N ω 1 i j = 0)
    (hN : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → N ω (t + 1) i j =
      N ω t i j + if (c ω t = i ∧ d ω t = j) ∨ (c ω t = j ∧ d ω t = i) then 1 else 0)
    (hwa : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ a → w ω t a j = ∑ r ∈ range (N ω t a j), ξ j r ω)
    (hw : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → w ω t i j + w ω t j i = N ω t i j)
    (hu : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → 0 < N ω t i j →
      u ω t i j = w ω t i j / N ω t i j + √(α * Real.log t / N ω t i j))
    (hu0 : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ a → N ω t a j = 0 → q j ≤ u ω t a j)
    (huii : ∀ ω, ∀ t ≥ 1, ∀ i, u ω t i i = 1 / 2)
    (hc : ∀ ω, ∀ t ≥ 1, (∃ k, ∀ j, 1 / 2 ≤ u ω t k j) → ∀ j, 1 / 2 ≤ u ω t (c ω t) j)
    (hd : ∀ ω, ∀ t ≥ 1, ∀ j, u ω t j (c ω t) ≤ u ω t (d ω t) (c ω t)) :
    let Δ : Fin K → ℝ := fun j => if j = a then 0 else q j - 1 / 2
    let Δmax : ℝ := univ.sup' ⟨a, mem_univ a⟩ Δ
    let m : Fin K → Fin K → ℝ := fun i j =>
      if i = a then Δ j else if j = a then Δ i else min (Δ i) (Δ j)
    let R : ℕ → Ω → ℝ := fun n ω => ∑ t ∈ Icc 1 n, (Δ (c ω t) + Δ (d ω t)) / 2
    let C : ℕ → ℝ := fun n =>
      ∑ i, ∑ j ∈ Ioi i, (Δ i + Δ j) / 2 * (4 * α * Real.log n / m i j ^ 2 + 1)
    let B : Ω → ℝ≥0∞ := fun ω => ∑' t : ℕ, Set.indicator {ω | ∃ j, j ≠ a ∧ ∃ s ∈ Ico 1 t,
      (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} 1 ω
    (Measurable B ∧ ∫⁻ ω, B ω ∂μ ≤ ENNReal.ofReal ((K - 1) / (2 * (α - 1)))) ∧
      (∀ n ω, ENNReal.ofReal (R n ω) ≤ ENNReal.ofReal Δmax * B ω + ENNReal.ofReal (C n)) ∧
      ∀ n, ∫⁻ ω, ENNReal.ofReal (R n ω) ∂μ ≤
        ENNReal.ofReal (Δmax * ((K - 1) / (2 * (α - 1))) + C n) := by
  intro Δ Δmax m R C B
  classical
  set bad : ℕ → Set Ω := fun t => {ω | ∃ j, j ≠ a ∧ ∃ s ∈ Ico 1 t,
    (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} with hbad_def
  have hbadm : ∀ t, MeasurableSet (bad t) := measurableSet_bad a q α ξ hξm
  have hα0 : 0 ≤ α := by linarith
  have hK1 : 1 ≤ K := Fin.pos a
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  -- The measure of a bad round.
  have hμbad : ∀ t, μ (bad t) ≤
      ENNReal.ofReal (((K : ℝ) - 1) * ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α))) := by
    intro t
    rcases Nat.lt_or_ge t 1 with ht | ht
    · have : bad t = ∅ := by
        ext ω; simp only [bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, -, s, hs, -⟩; simp at hs; omega
      rw [this, measure_empty]; exact zero_le
    have hsub : bad t ⊆ ⋃ j ∈ univ.erase a, ⋃ s ∈ Ico 1 t,
        {ω | (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} := by
      intro ω hω
      obtain ⟨j, hj, s, hs, h⟩ := hω
      simp only [Set.mem_iUnion]
      exact ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, s, hs, h⟩
    calc μ (bad t) ≤ ∑ j ∈ univ.erase a, ∑ s ∈ Ico 1 t,
          μ {ω | (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} :=
          (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
            (sum_le_sum fun j _ => measure_biUnion_finset_le _ _))
      _ ≤ ∑ j ∈ univ.erase a, ∑ s ∈ Ico 1 t, ENNReal.ofReal ((t : ℝ) ^ (-(2 * α))) :=
          sum_le_sum fun j hj => sum_le_sum fun s hs =>
            measure_mean_lt_le' hα0 hξm hξ01 hξind hξmean (ne_of_mem_erase hj)
              (mem_Ico.1 hs).1 ht
      _ = ENNReal.ofReal (((K : ℝ) - 1) * ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α))) := by
          rw [sum_const, sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
            Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul, ← ENNReal.ofReal_natCast (K - 1),
            ← ENNReal.ofReal_natCast (t - 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub hK1, Nat.cast_one, mul_assoc]
  have hB : Measurable B := Measurable.tsum fun t => measurable_one.indicator (hbadm t)
  have hEB : ∫⁻ ω, B ω ∂μ ≤ ENNReal.ofReal ((K - 1) / (2 * (α - 1))) := by
    calc ∫⁻ ω, B ω ∂μ = ∑' t, μ (bad t) := by
          rw [lintegral_tsum fun t => (measurable_one.indicator (hbadm t)).aemeasurable]
          exact tsum_congr fun t => lintegral_indicator_one (hbadm t)
      _ ≤ ∑' t : ℕ, ENNReal.ofReal (((K : ℝ) - 1) * ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α))) :=
          tsum_le_tsum hμbad
      _ ≤ _ := by
          refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (mul_nonneg (by linarith)
            (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ t ∈ range M, ((K : ℝ) - 1) * ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α))
              = ((K : ℝ) - 1) * ∑ t ∈ range M, ((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (-(2 * α)) := by
                rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
            _ ≤ ((K : ℝ) - 1) * (1 / (2 * α - 2)) :=
                mul_le_mul_of_nonneg_left (sum_mul_rpow_le hα M) (by linarith)
            _ = (K - 1) / (2 * (α - 1)) := by
                have : α - 1 ≠ 0 := by linarith
                field_simp
  have hrun : ∀ ω, Run a q α (fun j r => ξ j r ω) (c ω) (d ω) (N ω) (w ω) (u ω) := fun ω =>
    ⟨hN1 ω, hN ω, hwa ω, hw ω, hu ω, hu0 ω, huii ω, hc ω, hd ω⟩
  have hMax : ∀ j, gap a q j ≤ Δmax := fun j => le_sup' Δ (mem_univ j)
  have hΔmax0 : 0 ≤ Δmax := (gap_nonneg hq a).trans (hMax a)
  -- A round that is not good is bad.
  have hbad_of : ∀ ω t, 1 ≤ t → ¬ Good a q α (N ω) (w ω) t → ω ∈ bad t := by
    intro ω t ht hg
    simp only [Good, not_forall] at hg
    obtain ⟨j, hj, hN0, hlt⟩ := hg
    refine ⟨j, hj, N ω t a j, mem_Ico.2 ⟨hN0, ?_⟩, ?_⟩
    · have := (hrun ω).N_le ht (Ne.symm hj); omega
    · rw [← hwa ω t ht j hj]; exact lt_of_not_ge hlt
  have hC0 : ∀ n, 0 ≤ C n := fun n => sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (add_nonneg (gap_nonneg hq i) (gap_nonneg hq j)) two_pos.le)
      (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα0)
        (Real.log_natCast_nonneg n)) (sq_nonneg _)) zero_le_one)
  have hR : ∀ n ω, ENNReal.ofReal (R n ω) ≤ ENNReal.ofReal Δmax * B ω + ENNReal.ofReal (C n) := by
    intro n ω
    set S := (Icc 1 n).filter (fun t => ¬ Good a q α (N ω) (w ω) t)
    have hcount : (S.card : ℝ≥0∞) ≤ B ω := by
      calc (S.card : ℝ≥0∞) = ∑ t ∈ S, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ t ∈ S, Set.indicator (bad t) 1 ω := sum_le_sum fun t ht => by
            obtain ⟨ht1, hg⟩ := mem_filter.1 ht
            rw [Set.indicator_of_mem (hbad_of ω t (mem_Icc.1 ht1).1 hg)]
            rfl
        _ ≤ B ω := sum_le_tsum _
    calc ENNReal.ofReal (R n ω) ≤ ENNReal.ofReal (Δmax * S.card + C n) :=
          ENNReal.ofReal_le_ofReal ((hrun ω).regret_le hq hα0 hMax n)
      _ = ENNReal.ofReal Δmax * (S.card : ℝ≥0∞) + ENNReal.ofReal (C n) := by
          rw [ENNReal.ofReal_add (by positivity) (hC0 n), ENNReal.ofReal_mul hΔmax0,
            ENNReal.ofReal_natCast]
      _ ≤ _ := by gcongr
  refine ⟨⟨hB, hEB⟩, hR, fun n => ?_⟩
  have hK0 : 0 ≤ ((K : ℝ) - 1) / (2 * (α - 1)) := div_nonneg (by linarith) (by linarith)
  calc ∫⁻ ω, ENNReal.ofReal (R n ω) ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal Δmax * B ω + ENNReal.ofReal (C n)) ∂μ :=
        lintegral_mono fun ω => hR n ω
    _ = ENNReal.ofReal Δmax * ∫⁻ ω, B ω ∂μ + ENNReal.ofReal (C n) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hB, lintegral_const,
          measure_univ, mul_one]
    _ ≤ ENNReal.ofReal Δmax * ENNReal.ofReal ((K - 1) / (2 * (α - 1))) +
          ENNReal.ofReal (C n) := by gcongr
    _ = ENNReal.ofReal (Δmax * ((K - 1) / (2 * (α - 1))) + C n) := by
        rw [ENNReal.ofReal_add (mul_nonneg hΔmax0 hK0) (hC0 n), ENNReal.ofReal_mul hΔmax0]

/-- **If the champion is kept while it stays plausible, the logarithmic term of the regret of
relative upper confidence bounds has one summand per arm.** Let $K \ge 1$ arms be compared in pairs,
let $a$ be one of them, and for every other arm $j$ let $1/2 < p_j$. On a probability space, for
every arm $j \ne a$ let $\xi_{j,1}, \xi_{j,2}, \dots$ be independent random variables with values in
$[0, 1]$ almost surely and mean $p_j$: the outcomes of the successive comparisons of $a$ with $j$.
Let $\alpha > 1/2$. For every outcome, a run is given by arms $c_t$ (the champion) and $d_t$ (the
challenger), natural numbers $N_t(i, j)$ (the comparisons of $i$ and $j$ before round $t$) and real
numbers $w_t(i, j)$ (the wins of $i$ over $j$) and $u_t(i, j)$ (the upper bounds), for rounds
$t \ge 1$ and arms $i, j$, such that $N_1(i, j) = 0$ for all arms $i, j$ and, for every round
$t \ge 1$:

1. for $i \ne j$, $N_{t+1}(i, j)$ is $N_t(i, j) + 1$ if $\{c_t, d_t\} = \{i, j\}$ and
   $N_t(i, j)$ otherwise;
2. $w_t(a, j) = \xi_{j,1} + \dots + \xi_{j, N_t(a, j)}$ for $j \ne a$, and
   $w_t(i, j) + w_t(j, i) = N_t(i, j)$ for $i \ne j$;
3. $u_t(i, i) = 1/2$; $u_t(i, j) = w_t(i, j) / N_t(i, j) + \sqrt{\alpha \ln t / N_t(i, j)}$ if
   $i \ne j$ and $N_t(i, j) > 0$; and $u_t(a, j) \ge p_j$ if $j \ne a$ and $N_t(a, j) = 0$;
4. if some arm $k$ has $u_t(k, j) \ge 1/2$ for every arm $j$, then so has $c_t$; and
   $u_t(j, c_t) \le u_t(d_t, c_t)$ for every arm $j$;
5. the champion is kept while it stays plausible: $c_{t+1} = c_t$ if $u_{t+1}(c_t, j) \ge 1/2$
   for every arm $j$.

Let $\Delta_a = 0$, $\Delta_j = p_j - 1/2$ for $j \ne a$ and $\Delta_{\max} = \max_j \Delta_j$; for
$i \ne j$ let $m_{ij}$ be the smaller of the nonzero numbers among $\Delta_i$ and $\Delta_j$, and
let $D = \sum_{i < j} 4 \alpha / m_{ij}^2$. The regret after $n$ rounds is
$R_n = \sum_{t=1}^n (\Delta_{c_t} + \Delta_{d_t}) / 2$. Let $T$ be the last round $t \ge 1$ at
which, for some arm $j \ne a$ and some $1 \le s < t$, the mean of $\xi_{j,1}, \dots, \xi_{j,s}$ is
below $p_j - \sqrt{\alpha \ln t / s}$ ($T = 0$ if there is no such round, $T = \infty$ if there are
infinitely many). Then:

1. $T$ is a random variable with values in $[0, \infty]$, and
   $P(T \ge k) \le \frac{2 \alpha}{2 \alpha - 1} (K - 1) k^{1 - 2 \alpha}$ for every integer
   $k \ge 1$;
2. if $\alpha > 1$, then $E T \le (K - 1) \alpha / (\alpha - 1)$;
3. for every outcome with $T$ finite and every $n$,
   $R_n \le \sum_{j \ne a} \big(\frac{2 \alpha \ln n}{\Delta_j} + \frac{\Delta_j}{2}\big) +
   2 \Delta_{\max} (T + D \ln (2 D))$.

Source: derived here, for a variant of the champion rule, by the arguments of the proofs of
Proposition 2 (pp. 14–15) and Theorem 4 (pp. 15–16) of [M. Zoghi, S. Whiteson, R. Munos and M. de
Rijke, *Relative upper confidence bound for the K-armed dueling bandit problem*, Proceedings of the
31st International Conference on Machine Learning, PMLR 32(2), 10–18, 2014][zoghi2014relative]
(read: Algorithm 1, Lemma 1, Table 1, Proposition 2, Definition 3, Theorem 4 and their proofs).
There the winner stays the hypothesized best arm after a time that is bounded as here, the
hypothesized best arm is champion with probability $1/2$, and the logarithmic term, with one summand
$2 \alpha (\Delta_j + 4 \Delta_{\max}) \ln n / \Delta_j^2$ for each arm, includes the waiting times
until $a$ is champion again. -/
theorem relativeUCB_keep_regret_le [IsProbabilityMeasure μ] {K : ℕ} (a : Fin K) (q : Fin K → ℝ)
    (hq : ∀ j, j ≠ a → 1 / 2 < q j) {α : ℝ} (hα : 1 / 2 < α) (ξ : Fin K → ℕ → Ω → ℝ)
    (hξm : ∀ j, j ≠ a → ∀ r, Measurable (ξ j r))
    (hξ01 : ∀ j, j ≠ a → ∀ r, ∀ᵐ ω ∂μ, ξ j r ω ∈ Set.Icc (0 : ℝ) 1)
    (hξind : ∀ j, j ≠ a → iIndepFun (ξ j) μ)
    (hξmean : ∀ j, j ≠ a → ∀ r, ∫ ω, ξ j r ω ∂μ = q j)
    (c d : Ω → ℕ → Fin K) (N : Ω → ℕ → Fin K → Fin K → ℕ) (w u : Ω → ℕ → Fin K → Fin K → ℝ)
    (hN1 : ∀ ω i j, N ω 1 i j = 0)
    (hN : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → N ω (t + 1) i j =
      N ω t i j + if (c ω t = i ∧ d ω t = j) ∨ (c ω t = j ∧ d ω t = i) then 1 else 0)
    (hwa : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ a → w ω t a j = ∑ r ∈ range (N ω t a j), ξ j r ω)
    (hw : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → w ω t i j + w ω t j i = N ω t i j)
    (hu : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → 0 < N ω t i j →
      u ω t i j = w ω t i j / N ω t i j + √(α * Real.log t / N ω t i j))
    (hu0 : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ a → N ω t a j = 0 → q j ≤ u ω t a j)
    (huii : ∀ ω, ∀ t ≥ 1, ∀ i, u ω t i i = 1 / 2)
    (hc : ∀ ω, ∀ t ≥ 1, (∃ k, ∀ j, 1 / 2 ≤ u ω t k j) → ∀ j, 1 / 2 ≤ u ω t (c ω t) j)
    (hd : ∀ ω, ∀ t ≥ 1, ∀ j, u ω t j (c ω t) ≤ u ω t (d ω t) (c ω t))
    (hkeep : ∀ ω, ∀ t ≥ 1, (∀ j, 1 / 2 ≤ u ω (t + 1) (c ω t) j) → c ω (t + 1) = c ω t) :
    let Δ : Fin K → ℝ := fun j => if j = a then 0 else q j - 1 / 2
    let Δmax : ℝ := univ.sup' ⟨a, mem_univ a⟩ Δ
    let m : Fin K → Fin K → ℝ := fun i j =>
      if i = a then Δ j else if j = a then Δ i else min (Δ i) (Δ j)
    let R : ℕ → Ω → ℝ := fun n ω => ∑ t ∈ Icc 1 n, (Δ (c ω t) + Δ (d ω t)) / 2
    let D : ℝ := ∑ i, ∑ j ∈ Ioi i, 4 * α / m i j ^ 2
    let T : Ω → ℝ≥0∞ := fun ω => ⨆ t : ℕ, Set.indicator {ω | ∃ j, j ≠ a ∧ ∃ s ∈ Ico 1 t,
      (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} (fun _ => (t : ℝ≥0∞)) ω
    (Measurable T ∧ (∀ k : ℕ, 1 ≤ k → μ {ω | (k : ℝ≥0∞) ≤ T ω} ≤
        ENNReal.ofReal (2 * α / (2 * α - 1) * (K - 1) * (k : ℝ) ^ (1 - 2 * α))) ∧
      (1 < α → ∫⁻ ω, T ω ∂μ ≤ ENNReal.ofReal ((K - 1) * α / (α - 1)))) ∧
      ∀ ω, T ω ≠ ∞ → ∀ n, R n ω ≤ ∑ j ∈ univ.erase a, (2 * α * Real.log n / Δ j + Δ j / 2) +
        2 * Δmax * ((T ω).toReal + D * Real.log (2 * D)) := by
  intro Δ Δmax m R D T
  classical
  set bad : ℕ → Set Ω := fun t => {ω | ∃ j, j ≠ a ∧ ∃ s ∈ Ico 1 t,
    (∑ r ∈ range s, ξ j r ω) / s < q j - √(α * Real.log t / s)} with hbad_def
  have hbadm : ∀ t, MeasurableSet (bad t) := measurableSet_bad a q α ξ hξm
  have hα0 : 0 ≤ α := by linarith
  have hK1 : 1 ≤ K := Fin.pos a
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  -- `E k`: some bad round at or after `k`.
  set E : ℕ → Set Ω := fun k => ⋃ t, ⋃ (_ : k ≤ t), bad t with hE_def
  have hμE : ∀ k : ℕ, 1 ≤ k → μ (E k) ≤
      ENNReal.ofReal (2 * α / (2 * α - 1) * (K - 1) * (k : ℝ) ^ (1 - 2 * α)) := by
    intro k hk
    set H : Fin K → ℕ → Set Ω := fun j s => {ω | (∑ r ∈ range (s + 1), ξ j r ω) /
      ((s + 1 : ℕ) : ℝ) < q j - √(α * Real.log ((max k (s + 2) : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))}
    have hsub : E k ⊆ ⋃ j ∈ univ.erase a, ⋃ s : ℕ, H j s := by
      intro ω hω
      simp only [E, bad, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
      obtain ⟨t, hkt, j, hj, s, hs, h⟩ := hω
      obtain ⟨hs1, hst⟩ := mem_Ico.1 hs
      simp only [Set.mem_iUnion]
      refine ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩, s - 1, ?_⟩
      have e : s - 1 + 1 = s := by omega
      simp only [H, Set.mem_ofPred_eq, e]
      refine lt_of_lt_of_le h (sub_le_sub_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hα0) (Nat.cast_nonneg _))) _)
      · have : 1 ≤ max k (s - 1 + 2) := le_max_of_le_left hk
        exact_mod_cast this
      · exact_mod_cast max_le hkt (by omega)
    calc μ (E k) ≤ ∑ j ∈ univ.erase a, ∑' s, μ (H j s) :=
          (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
            (sum_le_sum fun j _ => measure_iUnion_le _))
      _ ≤ ∑ j ∈ univ.erase a, ∑' s : ℕ,
            ENNReal.ofReal (((max k (s + 2) : ℕ) : ℝ) ^ (-(2 * α))) :=
          sum_le_sum fun j hj => tsum_le_tsum fun s =>
            measure_mean_lt_le' hα0 hξm hξ01 hξind hξmean (ne_of_mem_erase hj)
              (by omega : 1 ≤ s + 1) (le_max_of_le_left hk)
      _ ≤ ∑ j ∈ univ.erase a, ENNReal.ofReal (2 * α / (2 * α - 1) * (k : ℝ) ^ (1 - 2 * α)) := by
          refine sum_le_sum fun j _ => ENNReal.tsum_le_of_sum_range_le fun M => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => Real.rpow_nonneg (Nat.cast_nonneg _) _]
          exact ENNReal.ofReal_le_ofReal (sum_max_rpow_le hα hk M)
      _ = ENNReal.ofReal (2 * α / (2 * α - 1) * (K - 1) * (k : ℝ) ^ (1 - 2 * α)) := by
          rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast (K - 1),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub hK1, Nat.cast_one]
          congr 1
          ring
  have hT : Measurable T := Measurable.iSup fun t => measurable_const.indicator (hbadm t)
  -- `T ≥ k` only if some round at or after `k` is bad.
  have hTE : ∀ k : ℕ, 1 ≤ k → {ω | (k : ℝ≥0∞) ≤ T ω} ⊆ E k := by
    intro k hk ω hω
    by_contra hnot
    simp only [E, Set.mem_iUnion, not_exists] at hnot
    have hle : T ω ≤ ((k - 1 : ℕ) : ℝ≥0∞) := iSup_le fun t => by
      by_cases ht : ω ∈ bad t
      · rw [Set.indicator_of_mem ht]
        have : t < k := by
          by_contra h
          exact hnot t (by omega) ht
        exact_mod_cast (by omega : t ≤ k - 1)
      · rw [Set.indicator_of_notMem ht]
        exact zero_le
    have h2 : (k : ℝ≥0∞) ≤ ((k - 1 : ℕ) : ℝ≥0∞) := (show (k : ℝ≥0∞) ≤ T ω from hω).trans hle
    norm_cast at h2
    omega
  -- `T` is at most the number of `k ≥ 1` with a bad round at or after `k`.
  have hTsum : ∀ ω, T ω ≤ ∑' k : ℕ, Set.indicator (E (k + 1)) 1 ω := by
    intro ω
    refine iSup_le fun t => ?_
    by_cases ht : ω ∈ bad t
    · rw [Set.indicator_of_mem ht]
      calc (t : ℝ≥0∞) = ∑ k ∈ range t, (1 : ℝ≥0∞) := by simp
        _ = ∑ k ∈ range t, Set.indicator (E (k + 1)) 1 ω := sum_congr rfl fun k hk => by
            rw [Set.indicator_of_mem]
            · rfl
            · simp only [E, Set.mem_iUnion]
              exact ⟨t, by rw [mem_range] at hk; omega, ht⟩
        _ ≤ _ := sum_le_tsum _
    · rw [Set.indicator_of_notMem ht]
      exact zero_le
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hbadm t
  refine ⟨⟨hT, fun k hk => (measure_mono (hTE k hk)).trans (hμE k hk), fun hα1 => ?_⟩, ?_⟩
  · calc ∫⁻ ω, T ω ∂μ ≤ ∫⁻ ω, ∑' k : ℕ, Set.indicator (E (k + 1)) 1 ω ∂μ :=
          lintegral_mono hTsum
      _ = ∑' k : ℕ, μ (E (k + 1)) := by
          rw [lintegral_tsum fun k => (measurable_one.indicator (hEm (k + 1))).aemeasurable]
          exact tsum_congr fun k => lintegral_indicator_one (hEm (k + 1))
      _ ≤ ∑' k : ℕ, ENNReal.ofReal
            (2 * α / (2 * α - 1) * (K - 1) * ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * α)) :=
          tsum_le_tsum fun k => hμE (k + 1) (by omega)
      _ ≤ ENNReal.ofReal ((K - 1) * α / (α - 1)) := by
          refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
          have h2 : 0 < 2 * α - 1 := by linarith
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (mul_nonneg
            (div_nonneg (by linarith) h2.le) (by linarith))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_sum]
          calc 2 * α / (2 * α - 1) * (K - 1) * ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * α)
              ≤ 2 * α / (2 * α - 1) * (K - 1) * ((2 * α - 1) / (2 * α - 2)) :=
                mul_le_mul_of_nonneg_left (sum_succ_rpow_le hα1 M)
                  (mul_nonneg (div_nonneg (by linarith) h2.le) (by linarith))
            _ = (K - 1) * α / (α - 1) := by
                have : α - 1 ≠ 0 := by linarith
                field_simp
  · intro ω hTω n
    have hrun : Run a q α (fun j r => ξ j r ω) (c ω) (d ω) (N ω) (w ω) (u ω) :=
      ⟨hN1 ω, hN ω, hwa ω, hw ω, hu ω, hu0 ω, huii ω, hc ω, hd ω⟩
    have hMax : ∀ j, gap a q j ≤ Δmax := fun j => le_sup' Δ (mem_univ j)
    have hΔmax0 : 0 ≤ Δmax := (gap_nonneg hq a).trans (hMax a)
    have hq1 : ∀ j, j ≠ a → q j ≤ 1 := by
      intro j hj
      rw [← hξmean j hj 0]
      calc ∫ ω, ξ j 0 ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
            integral_mono_ae (Integrable.of_mem_Icc 0 1 (hξm j hj 0).aemeasurable (hξ01 j hj 0))
              (integrable_const 1) (by filter_upwards [hξ01 j hj 0] with ω h using h.2)
        _ = 1 := by simp
    set T₀ := ⌊(T ω).toReal⌋₊
    have hgood : ∀ t, T₀ < t → Good a q α (N ω) (w ω) t := by
      intro t ht
      by_contra hg
      have ht1 : 1 ≤ t := by omega
      simp only [Good, not_forall] at hg
      obtain ⟨j, hj, hN0, hlt⟩ := hg
      have hb : ω ∈ bad t := by
        refine ⟨j, hj, N ω t a j, mem_Ico.2 ⟨hN0, ?_⟩, ?_⟩
        · have := hrun.N_le ht1 (Ne.symm hj); omega
        · rw [← hwa ω t ht1 j hj]; exact lt_of_not_ge hlt
      have h1 : (t : ℝ≥0∞) ≤ T ω :=
        le_iSup_of_le (f := fun t => Set.indicator (bad t) (fun _ => (t : ℝ≥0∞)) ω) t
          (by rw [Set.indicator_of_mem hb])
      have h2 : (t : ℝ) ≤ (T ω).toReal := by
        have := ENNReal.toReal_mono hTω h1
        simpa using this
      have h3 : t ≤ T₀ := Nat.le_floor h2
      omega
    refine (hrun.regret_le_of_keep hq hq1 (by linarith) (hkeep ω) hMax hgood n).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
      (Nat.floor_le ENNReal.toReal_nonneg) le_rfl) (by linarith))

end Probability

end Cslib.MachineLearning.DuelingBandit
