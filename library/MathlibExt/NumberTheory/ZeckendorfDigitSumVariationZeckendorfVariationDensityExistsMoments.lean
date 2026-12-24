/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Zeckendorf variation densities

The theorem `zeckendorf_variation_density_exists_moments` gives existence of the natural
densities, finiteness of all absolute moments, and a zero first signed moment.
-/

namespace MetaMathlibExt

@[expose] public section

open Nat (fib zeckendorf)
open Filter Finset
open scoped Topology

section Helpers

private abbrev digitLength (n : ℕ) : ℕ := (zeckendorf n).length

private def variation (r n : ℕ) : ℤ :=
  (digitLength (n + r) : ℤ) - digitLength n

private noncomputable def blockSum (w : ℤ → ℝ) (r N : ℕ) : ℝ :=
  ∑ n ∈ range N, w (variation r n)

private theorem digitLength_le {n j : ℕ} (hn : n < fib j) : digitLength n ≤ j := by
  classical
  let : IsTrans ℕ (fun a b => b + 2 ≤ a) := ⟨fun a b c hab hbc => by omega⟩
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  change (zeckendorf n ++ [0]).IsChain (fun a b => b + 2 ≤ a) at hrep
  rw [List.isChain_iff_pairwise, List.pairwise_append] at hrep
  have hnd : (zeckendorf n).Nodup := hrep.1.imp fun h => by omega
  have hs : (zeckendorf n).toFinset ⊆ range j := by
    intro i hi
    have hle : fib i ≤ n := by
      simpa using List.le_sum_of_mem (List.mem_map_of_mem (f := fib) (List.mem_toFinset.mp hi))
    exact mem_range.mpr (lt_of_not_ge fun hij => (not_le_of_gt hn) ((Nat.fib_mono hij).trans hle))
  simpa [List.toFinset_card_of_nodup hnd] using card_le_card hs

private theorem digitLength_fib_add {j v : ℕ} (hv : v < fib j) :
    digitLength (fib (j + 1) + v) = digitLength v + 1 := by
  have hp : 0 < fib (j + 1) + v := by
    have := Nat.fib_pos.mpr (show 0 < j + 1 by omega)
    omega
  have hg : Nat.greatestFib (fib (j + 1) + v) = j + 1 := by
    apply le_antisymm
    · apply Nat.lt_add_one_iff.mp
      apply Nat.greatestFib_lt.mpr
      rw [Nat.fib_add_two]
      omega
    · exact Nat.le_greatestFib.mpr (Nat.le_add_right _ _)
  simp only [digitLength, Nat.zeckendorf_of_pos hp, hg, Nat.add_sub_cancel_left, List.length_cons]

private theorem variation_fib_add {r j v : ℕ} (hv : v + r < fib j) :
    variation r (fib (j + 1) + v) = variation r v := by
  rw [variation, Nat.add_assoc, digitLength_fib_add hv,
    digitLength_fib_add (show v < fib j by omega), variation]
  push_cast
  ring

private theorem variation_natAbs_le {r n j : ℕ} (h : n + r < fib j) :
    (variation r n).natAbs ≤ j := by
  have h₁ := digitLength_le h
  have h₂ := digitLength_le (show n < fib j by omega)
  unfold variation
  omega

private theorem blockSum_error (w : ℤ → ℝ)
    (hw : ∀ d, |w d| ≤ (7 / 6 : ℝ) ^ d.natAbs) {r j B : ℕ}
    (hr : r ≤ fib (j + 1)) (hB : B ≤ fib j) :
    |blockSum w r (fib (j + 1) + B) - blockSum w r (fib (j + 1)) - blockSum w r B| ≤
      (2 * r : ℝ) * (7 / 6 : ℝ) ^ (j + 3) := by
  -- Adding the leading Fibonacci term preserves variation unless the shift crosses the cutoff.
  let S := (range B).filter fun v => fib j ≤ v + r
  have hcard : S.card ≤ r := by
    calc
      S.card ≤ (Ico (fib j - r) (fib j)).card := by
        apply card_le_card
        intro v hv
        obtain ⟨hv, hvr⟩ := mem_filter.mp hv
        exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hv; omega⟩
      _ ≤ r := by rw [Nat.card_Ico]; omega
  have hsum :
      (∑ v ∈ range B, (w (variation r (fib (j + 1) + v)) - w (variation r v))) =
        ∑ v ∈ S, (w (variation r (fib (j + 1) + v)) - w (variation r v)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    split_ifs with hv
    · rfl
    · rw [variation_fib_add (by omega), sub_self]
  simp only [blockSum, sum_range_add, add_sub_cancel_left, ← sum_sub_distrib, hsum]
  calc
    |∑ v ∈ S, (w (variation r (fib (j + 1) + v)) - w (variation r v))| ≤
        ∑ v ∈ S, |w (variation r (fib (j + 1) + v)) - w (variation r v)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, 2 * (7 / 6 : ℝ) ^ (j + 3) := by
      apply sum_le_sum
      intro v hv
      have hvB := mem_range.mp (mem_filter.mp hv).1
      have hf₁ : fib (j + 2) = fib j + fib (j + 1) := Nat.fib_add_two
      have hf₂ : fib (j + 3) = fib (j + 1) + fib (j + 2) := Nat.fib_add_two
      have h₁ := variation_natAbs_le (r := r) (n := fib (j + 1) + v) (j := j + 3) (by omega)
      have h₂ := variation_natAbs_le (r := r) (n := v) (j := j + 3) (by omega)
      have bound (d : ℤ) (hd : d.natAbs ≤ j + 3) : |w d| ≤ (7 / 6 : ℝ) ^ (j + 3) :=
        (hw d).trans (pow_le_pow_right₀ (by norm_num) hd)
      exact (abs_sub _ _).trans (by linarith [bound _ h₁, bound _ h₂])
    _ ≤ (2 * r : ℝ) * (7 / 6 : ℝ) ^ (j + 3) := by
      simp only [sum_const, nsmul_eq_mul]
      have hc : (S.card : ℝ) ≤ r := by exact_mod_cast hcard
      calc
        (S.card : ℝ) * (2 * (7 / 6 : ℝ) ^ (j + 3)) ≤ r * (2 * (7 / 6 : ℝ) ^ (j + 3)) := by
          gcongr
        _ = _ := by ring

private theorem fib_geometric (j : ℕ) : (4 / 3 : ℝ) ^ j ≤ fib (j + 2) := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib]
  | one => norm_num [Nat.fib]
  | more j ih ih' =>
    change (4 / 3 : ℝ) ^ (j + 1 + 1) ≤ fib (j + 4)
    rw [show fib (j + 4) = fib (j + 2) + fib (j + 3) from Nat.fib_add_two, Nat.cast_add]
    rw [pow_succ] at ih' ⊢
    rw [pow_succ]
    linarith [pow_nonneg (show 0 ≤ (4 / 3 : ℝ) by norm_num) j]

private theorem fib_tendsto : Tendsto fib atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun N => ⟨N + 1, fun j hj => ?_⟩
  have := Nat.le_fib_add_one j
  omega

private theorem fib_pos_cast (j : ℕ) : (0 : ℝ) < (fib (j + 2) : ℝ) := by
  exact_mod_cast Nat.fib_pos.mpr (show 0 < j + 2 by omega)

private theorem normalized_error (w : ℤ → ℝ)
    (hw : ∀ d, |w d| ≤ (7 / 6 : ℝ) ^ d.natAbs) {r i B : ℕ}
    (hr : r ≤ fib (i + 3)) (hB : B ≤ fib (i + 2)) :
    |blockSum w r (fib (i + 3) + B) - blockSum w r (fib (i + 3)) - blockSum w r B| ≤
      ((2 * r : ℝ) * (7 / 6 : ℝ) ^ 5 * (7 / 8 : ℝ) ^ i) * fib (i + 3) := by
  apply (blockSum_error w hw (j := i + 2) hr hB).trans
  have hf := (fib_geometric i).trans (show (fib (i + 2) : ℝ) ≤ fib (i + 3) by
    exact_mod_cast Nat.fib_mono (show i + 2 ≤ i + 3 by omega))
  calc
    (2 * r : ℝ) * (7 / 6 : ℝ) ^ (i + 2 + 3) =
        ((2 * r : ℝ) * (7 / 6 : ℝ) ^ 5 * (7 / 8 : ℝ) ^ i) * (4 / 3 : ℝ) ^ i := by
      rw [show i + 2 + 3 = i + 5 by omega, pow_add]
      calc
        _ = (2 * r : ℝ) * (7 / 6 : ℝ) ^ 5 * ((7 / 8 : ℝ) * (4 / 3)) ^ i := by
          norm_num
          ring
        _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private theorem converges_of_increment_bound {a : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ i in atTop, |a (i + 2) - a (i + 1)| ≤
      (1 / 2 : ℝ) * |a (i + 1) - a i| + C * (7 / 8 : ℝ) ^ i) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  let M := max (|a (K + 1) - a K| / (7 / 8 : ℝ) ^ K) (C / (3 / 8))
  have hMC : C ≤ (3 / 8 : ℝ) * M := by
    have hm : C / (3 / 8 : ℝ) ≤ M := le_max_right _ _
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 8)).mp hm]
  have hb : ∀ j, |a (K + j + 1) - a (K + j)| ≤ M * (7 / 8 : ℝ) ^ (K + j) := by
    intro j
    induction j with
    | zero =>
      simpa only [Nat.add_zero] using
        (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 7 / 8) K)).mp
          (le_max_left (|a (K + 1) - a K| / (7 / 8 : ℝ) ^ K) (C / (3 / 8)))
    | succ j ih =>
      simp only [Nat.add_succ]
      refine (hK (K + j) (by omega)).trans ?_
      have hp := pow_nonneg (show (0 : ℝ) ≤ 7 / 8 by norm_num) (K + j)
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hMC hp]
  have hs : Summable (fun j : ℕ => dist (a j) (a (j + 1))) := by
    apply (summable_nat_add_iff K).mp
    refine (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
      (by norm_num)).mul_left (M * (7 / 8 : ℝ) ^ K))).of_nonneg_of_le
      (fun _ => dist_nonneg) ?_
    intro j
    rw [dist_comm]
    simpa only [Real.dist_eq, Nat.add_comm j K, pow_add, mul_assoc] using hb j
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)

private theorem fibonacci_averages (w : ℤ → ℝ)
    (hw : ∀ d, |w d| ≤ (7 / 6 : ℝ) ^ d.natAbs) (r : ℕ) :
    ∃ L, Tendsto (fun i : ℕ => blockSum w r (fib (i + 2)) / fib (i + 2)) atTop (𝓝 L) := by
  -- The Fibonacci recurrence contracts successive differences of the normalized sums.
  let A : ℕ → ℝ := fun i => blockSum w r (fib (i + 2)) / fib (i + 2)
  let C : ℝ := (2 * r : ℝ) * (7 / 6 : ℝ) ^ 5
  apply converges_of_increment_bound (a := A) (C := C)
  filter_upwards [(fib_tendsto.comp (tendsto_add_atTop_nat 3)).eventually_ge_atTop r] with i hi
  let E := blockSum w r (fib (i + 4)) - blockSum w r (fib (i + 3)) -
    blockSum w r (fib (i + 2))
  have hf : fib (i + 4) = fib (i + 3) + fib (i + 2) := Nat.fib_add_two.trans (Nat.add_comm _ _)
  have hfr : (fib (i + 4) : ℝ) = (fib (i + 3) : ℝ) + fib (i + 2) := by exact_mod_cast hf
  have hpos₀ := fib_pos_cast i
  have hpos₁ : (0 : ℝ) < (fib (i + 3) : ℝ) := fib_pos_cast (i + 1)
  have hpos₂ : (0 : ℝ) < (fib (i + 4) : ℝ) := fib_pos_cast (i + 2)
  have hm : (fib (i + 2) : ℝ) ≤ fib (i + 3) := by
    exact_mod_cast Nat.fib_mono (show i + 2 ≤ i + 3 by omega)
  have hc : (fib (i + 2) : ℝ) / fib (i + 4) ≤ 1 / 2 := by
    apply (div_le_iff₀ hpos₂).2
    linarith
  have he : |E| / (fib (i + 4) : ℝ) ≤ C * (7 / 8 : ℝ) ^ i := by
    apply (div_le_iff₀ hpos₂).2
    have hb := normalized_error w hw hi (le_refl (fib (i + 2)))
    rw [← hf] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hstep : A (i + 2) - A (i + 1) =
      -((fib (i + 2) : ℝ) / fib (i + 4) * (A (i + 1) - A i)) + E / fib (i + 4) := by
    dsimp only [A, E]
    rw [hfr]
    field_simp [hpos₀.ne', hpos₁.ne', (show (fib (i + 3) : ℝ) + fib (i + 2) ≠ 0 by positivity)]
    ring
  rw [hstep]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_div, abs_of_pos hpos₀, abs_of_pos hpos₂, abs_div,
    abs_of_pos hpos₂]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) he

private theorem all_averages (w : ℤ → ℝ)
    (hw : ∀ d, |w d| ≤ (7 / 6 : ℝ) ^ d.natAbs) (r : ℕ) :
    ∃ L, Tendsto (fun N : ℕ => blockSum w r N / N) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := fibonacci_averages w hw r
  refine ⟨L, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  have hclose := (Metric.tendsto_atTop.mp hL) (ε / 4) (by positivity)
  have hz : Tendsto (fun i : ℕ => (2 * r : ℝ) * (7 / 6 : ℝ) ^ 5 * (7 / 8 : ℝ) ^ i)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
      (by norm_num)).const_mul ((2 * r : ℝ) * (7 / 6 : ℝ) ^ 5)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (show ∀ᶠ i in atTop,
      r ≤ fib (i + 3) ∧
        |blockSum w r (fib (i + 3)) / fib (i + 3) - L| < ε / 4 ∧
        (2 * r : ℝ) * (7 / 6 : ℝ) ^ 5 * (7 / 8 : ℝ) ^ i < ε / 4 from by
    obtain ⟨N, hN⟩ := hclose
    filter_upwards [(fib_tendsto.comp (tendsto_add_atTop_nat 3)).eventually_ge_atTop r,
      eventually_ge_atTop N, hz.eventually_lt_const (show 0 < ε / 4 by positivity)] with i hi hNi he
    exact ⟨hi, by simpa [Real.dist_eq] using hN (i + 1) (by omega), he⟩)
  -- Each large leading block uses a share of the error proportional to its length.
  let S : ℕ → ℝ := fun N => blockSum w r N - L * N
  let M : ℝ := ∑ n ∈ range (fib (K + 3)), |S n|
  have hS : ∀ N : ℕ, |S N| ≤ (ε / 2) * N + M := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hsmall : N < fib (K + 3)
      · have hterm : |S N| ≤ M :=
          single_le_sum (f := fun n => |S n|) (fun _ _ => abs_nonneg _) (mem_range.mpr hsmall)
        exact hterm.trans (le_add_of_nonneg_left (by positivity))
      · let i := Nat.greatestFib N - 3
        have hi : K + 3 ≤ Nat.greatestFib N := Nat.le_greatestFib.mpr (by omega)
        have hie : i + 3 = Nat.greatestFib N := by dsimp [i]; omega
        have hf₀ : fib (i + 3) ≤ N := by rw [hie]; exact Nat.fib_greatestFib_le _
        have hf₁ : N < fib (i + 4) := by
          rw [show i + 4 = Nat.greatestFib N + 1 by omega]
          exact Nat.lt_fib_greatestFib_add_one _
        let B := N - fib (i + 3)
        have hN : N = fib (i + 3) + B := by dsimp [B]; omega
        have hB : B ≤ fib (i + 2) := by
          have hf : fib (i + 4) = fib (i + 2) + fib (i + 3) := Nat.fib_add_two
          omega
        have hpos : (0 : ℝ) < (fib (i + 3) : ℝ) := fib_pos_cast (i + 1)
        have hBN : B < N := by
          have := Nat.fib_pos.mpr (show 0 < i + 3 by omega)
          omega
        obtain ⟨hr, havg, herr⟩ := hK i (by omega)
        have hb := normalized_error w hw hr hB
        rw [← hN] at hb
        have he : |S N - S (fib (i + 3)) - S B| ≤ (ε / 4) * fib (i + 3) := by
          have hcast : (N : ℝ) = (fib (i + 3) : ℝ) + B := by exact_mod_cast hN
          have heq : S N - S (fib (i + 3)) - S B =
              blockSum w r N - blockSum w r (fib (i + 3)) - blockSum w r B := by
            dsimp [S]
            linear_combination -L * hcast
          rw [heq]
          exact hb.trans (mul_le_mul_of_nonneg_right herr.le hpos.le)
        have ha : |S (fib (i + 3))| ≤ (ε / 4) * fib (i + 3) := by
          have heq : S (fib (i + 3)) =
              (blockSum w r (fib (i + 3)) / fib (i + 3) - L) * fib (i + 3) := by
            dsimp [S]
            field_simp [hpos.ne']
          rw [heq, abs_mul, abs_of_pos hpos]
          exact mul_le_mul_of_nonneg_right havg.le hpos.le
        calc
          |S N| = |(S N - S (fib (i + 3)) - S B) + S (fib (i + 3)) + S B| := by ring_nf
          _ ≤ |S N - S (fib (i + 3)) - S B| + |S (fib (i + 3))| + |S B| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ ≤ (ε / 2) * N + M := by
            have hc : (N : ℝ) = (fib (i + 3) : ℝ) + B := by exact_mod_cast hN
            linarith [ih B hBN, congrArg ((ε / 2) * ·) hc]
  obtain ⟨J, hJ⟩ := exists_nat_gt (M / (ε / 2))
  refine ⟨J + 1, fun N hN => ?_⟩
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjn : (J : ℝ) ≤ N := by exact_mod_cast (show J ≤ N by omega)
  have hMN : M < (ε / 2) * N := by
    have hlt := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp (hJ.trans_le hjn)
    linarith
  rw [Real.dist_eq]
  have he : blockSum w r N / N - L = S N / N := by
    dsimp [S]
    field_simp
  rw [he, abs_div, abs_of_pos hpos]
  exact (div_lt_iff₀ hpos).mpr (by linarith [hS N])

private noncomputable def frequency (r N : ℕ) (d : ℤ) : ℝ :=
  ((((range N).filter fun n => variation r n = d).card : ℕ) : ℝ) / N

private theorem frequency_tendsto (r : ℕ) (d : ℤ) :
    ∃ L, Tendsto (fun N => frequency r N d) atTop (𝓝 L) := by
  have hw (c : ℤ) : |(if c = d then (1 : ℝ) else 0)| ≤ (7 / 6 : ℝ) ^ c.natAbs := by
    split_ifs <;> simp only [abs_one, abs_zero]
    · exact one_le_pow₀ (by norm_num)
    · positivity
  obtain ⟨L, hL⟩ := all_averages _ hw r
  refine ⟨L, hL.congr fun N => ?_⟩
  simp only [frequency, blockSum, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  congr 1
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp

private theorem frequency_density {r : ℕ} {d : ℤ} {L : ℝ}
    (hL : Tendsto (fun N => frequency r N d) atTop (𝓝 L)) :
    Set.HasDensity {n : ℕ | variation r n = d} L := by
  apply Set.hasDensity_nat_iff.mpr
  refine hL.congr fun N => ?_
  have hset : {n : ℕ | variation r n = d} ∩ Set.Iio N =
      ↑((range N).filter fun n => variation r n = d) := by
    ext n
    simp [and_comm]
  change frequency r N d = (({n : ℕ | variation r n = d} ∩ Set.Iio N).ncard : ℝ) / N
  rw [hset, Set.ncard_coe_finset]
  rfl

private theorem frequency_nonneg (r N : ℕ) (d : ℤ) : 0 ≤ frequency r N d := by
  unfold frequency
  positivity

private theorem frequency_bound (r : ℕ) :
    ∃ C : ℝ, ∀ N d, frequency r N d ≤ C * (6 / 7 : ℝ) ^ d.natAbs := by
  -- The convergent exponential averages bound every individual frequency uniformly.
  let w : ℤ → ℝ := fun d => (7 / 6 : ℝ) ^ d.natAbs
  have hw (d : ℤ) : 0 ≤ w d := by dsimp [w]; positivity
  obtain ⟨L, hL⟩ := all_averages w (fun d => by rw [abs_of_nonneg (hw d)]) r
  obtain ⟨C, hC⟩ := hL.bddAbove_range
  refine ⟨C, fun N d => ?_⟩
  have hprod : frequency r N d * w d ≤ C := by
    have hsum : (∑ n ∈ (range N).filter (fun n => variation r n = d), w (variation r n)) ≤
        blockSum w r N :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hw (variation r n))
    have heq : (∑ n ∈ (range N).filter (fun n => variation r n = d), w (variation r n)) =
        (((range N).filter (fun n => variation r n = d)).card : ℝ) * w d := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun n hn => congrArg w (mem_filter.mp hn).2
    rw [heq] at hsum
    rw [frequency, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans (hC ⟨N, rfl⟩)
  have hp : 0 < w d := by dsimp [w]; positivity
  have hinv : (w d)⁻¹ = (6 / 7 : ℝ) ^ d.natAbs := by
    change ((7 / 6 : ℝ) ^ d.natAbs)⁻¹ = _
    rw [← inv_pow]
    norm_num
  simpa only [div_eq_mul_inv, hinv] using (le_div_iff₀ hp).mpr hprod

private theorem summable_geometric_moment (C : ℝ) (k : ℕ) :
    Summable fun d : ℤ => |(d : ℝ)| ^ k * (C * (6 / 7 : ℝ) ^ d.natAbs) := by
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ k * (6 / 7 : ℝ) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(6 / 7 : ℝ)‖ < 1)).mul_left C
  apply Summable.of_nat_of_neg
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_left_comm] using hs
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_left_comm] using hs

private theorem frequency_tsum (r N : ℕ) :
    (∑' d : ℤ, (d : ℝ) * frequency r N d) = blockSum (fun d => (d : ℝ)) r N / N := by
  classical
  let S := (range N).image (variation r)
  rw [tsum_eq_sum (s := S)]
  · simp only [frequency, mul_div_assoc', ← sum_div, blockSum]
    have hs := sum_fiberwise_of_maps_to
      (s := range N) (t := S) (g := variation r)
      (fun n hn => mem_image_of_mem (variation r) hn) (fun n => (variation r n : ℝ))
    rw [← hs]
    congr 1
    apply sum_congr rfl
    intro d _
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
  · intro d hd
    have he : (range N).filter (fun n => variation r n = d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hd (mem_image.mpr ⟨n, (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
    simp [frequency, he]

private theorem signed_average_zero (r : ℕ) :
    Tendsto (fun i : ℕ => blockSum (fun d => (d : ℝ)) r (fib (i + 2)) / fib (i + 2))
      atTop (𝓝 0) := by
  -- Telescoping leaves two blocks of length r at the ends of the counting interval.
  have h (N : ℕ) : blockSum (fun d => (d : ℝ)) r N =
      ∑ n ∈ range r, ((digitLength (n + N) : ℝ) - digitLength n) := by
    have he := congrArg (fun m => ∑ n ∈ range m, (digitLength n : ℝ)) (Nat.add_comm N r)
    rw [sum_range_add, sum_range_add] at he
    simp only [blockSum, variation, Int.cast_sub, Int.cast_natCast, sum_sub_distrib]
    have he' (a b : ℕ) :
        ∑ n ∈ range b, (digitLength (a + n) : ℝ) =
          ∑ n ∈ range b, (digitLength (n + a) : ℝ) :=
      sum_congr rfl fun n _ => by rw [Nat.add_comm]
    rw [he', he' r] at he
    linarith
  have hlim : Tendsto (fun i : ℕ => (r : ℝ) * ((i : ℝ) + 4) * (3 / 4 : ℝ) ^ i) atTop (𝓝 0) := by
    have hsum := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)
    have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    apply Summable.tendsto_atTop_zero
    convert (hsum.add (hgeom.mul_left 4)).mul_left (r : ℝ) using 1
    ext i
    simp only [pow_one]
    ring
  apply squeeze_zero_norm' _ hlim
  filter_upwards [(fib_tendsto.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop r] with i hi
  change r ≤ fib (i + 2) at hi
  rw [h, Real.norm_eq_abs, abs_div, abs_of_pos (fib_pos_cast i)]
  have hb :
      |∑ n ∈ range r, ((digitLength (n + fib (i + 2)) : ℝ) - digitLength n)| ≤
        (r : ℝ) * ((i : ℝ) + 4) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ range r, ((i : ℝ) + 4) := by
        apply sum_le_sum
        intro n hn
        have hf : fib (i + 4) = fib (i + 2) + fib (i + 3) := Nat.fib_add_two
        have hf' := Nat.fib_mono (show i + 2 ≤ i + 3 by omega)
        have hn' := mem_range.mp hn
        have ha : (digitLength (n + fib (i + 2)) : ℝ) ≤ (i : ℝ) + 4 := by
          exact_mod_cast digitLength_le (show n + fib (i + 2) < fib (i + 4) by omega)
        have hb : (digitLength n : ℝ) ≤ (i : ℝ) + 4 := by
          exact_mod_cast digitLength_le (show n < fib (i + 4) by omega)
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (digitLength (n + fib (i + 2)))],
          by linarith [Nat.cast_nonneg (α := ℝ) (digitLength n)]⟩
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  apply (div_le_iff₀ (fib_pos_cast i)).mpr
  apply hb.trans
  have hpow : (3 / 4 : ℝ) ^ i * (4 / 3 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  have hf := mul_le_mul_of_nonneg_left (fib_geometric i)
    (show 0 ≤ (r : ℝ) * ((i : ℝ) + 4) * (3 / 4 : ℝ) ^ i by positivity)
  rwa [mul_assoc _ ((3 / 4 : ℝ) ^ i), hpow, mul_one] at hf

end Helpers

/-- **Zeckendorf variation densities exist, with finite moments and mean zero.** For
$n \in \mathbb{N}$ let $s(n)$ be the number of terms in the Zeckendorf representation of $n$. For
every $r \in \mathbb{N}$ there is a function $\mu : \mathbb{Z} \to \mathbb{R}$ such that for every
$d \in \mathbb{Z}$ the set $\{n \in \mathbb{N} : s(n + r) - s(n) = d\}$ has natural density
$\mu(d)$, the series $\sum_{d \in \mathbb{Z}} |d|^k \mu(d)$ converges absolutely for every
$k \in \mathbb{N}$, and $\sum_{d \in \mathbb{Z}} d \, \mu(d) = 0$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Corollary 24 (`jis-2024-24.3.2-cor-24`), with the remark after it for
`r = 0`. -/
public theorem zeckendorf_variation_density_exists_moments (r : ℕ) :
    ∃ μ : ℤ → ℝ,
      (∀ d : ℤ, Set.HasDensity
        {n : ℕ | ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}
        (μ d)) ∧
      (∀ k : ℕ, Summable fun d : ℤ => |(d : ℝ)| ^ k * μ d) ∧
      ∑' d : ℤ, (d : ℝ) * μ d = 0
    := by
  classical
  choose μ hμ using frequency_tendsto r
  obtain ⟨C, hbound⟩ := frequency_bound r
  have hnonneg (d : ℤ) : 0 ≤ μ d :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hμ d) fun N => frequency_nonneg r N d
  have hle (d : ℤ) : μ d ≤ C * (6 / 7 : ℝ) ^ d.natAbs :=
    le_of_tendsto_of_tendsto' (hμ d) tendsto_const_nhds fun N => hbound N d
  refine ⟨μ, fun d => frequency_density (hμ d), fun k => ?_, ?_⟩
  · exact (summable_geometric_moment C k).of_nonneg_of_le
      (fun d => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hnonneg d))
      (fun d => mul_le_mul_of_nonneg_left (hle d) (pow_nonneg (abs_nonneg _) _))
  · have ht : Tendsto (fun N => ∑' d : ℤ, (d : ℝ) * frequency r N d)
        atTop (𝓝 (∑' d : ℤ, (d : ℝ) * μ d)) := by
      apply tendsto_tsum_of_dominated_convergence (summable_geometric_moment C 1)
      · intro d
        exact (hμ d).const_mul _
      · exact Eventually.of_forall fun N d => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (frequency_nonneg r N d), pow_one]
          exact mul_le_mul_of_nonneg_left (hbound N d) (abs_nonneg _)
    have hf := ht.comp (fib_tendsto.comp (tendsto_add_atTop_nat 2))
    have he := hf.congr fun i => frequency_tsum r (fib (i + 2))
    exact tendsto_nhds_unique he (signed_average_zero r)

end

end MetaMathlibExt
