/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.RearrangedMeanLimits
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Subsequences of alternating signs and the effect of permuting all terms -/

open Set Filter Topology Real Finset
open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator

namespace RearrangedMeanLimitsTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.1, Exercise 2.1.14, p. 59, https://www.jirka.org/ra/.
-- Positive even indices give an explicit subsequence that is constantly one.
example : ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, 0 < f n) ∧
    Tendsto (fun n ↦ (-1:ℝ) ^ f n) atTop (𝓝 1) := by
  refine ⟨fun n ↦ 2*(n+1),fun i j hij ↦ by dsimp; omega,fun _ ↦ by dsimp; omega,?_⟩
  simpa only [pow_mul,neg_one_sq,one_pow] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1))

private def alt (n : ℕ) : ℝ := (-1)^n
private lemma unit (n : ℕ) : |alt n| = 1 := by simp [alt,abs_pow]
private lemma low : ∃ᶠ n in atTop, alt n = -1 := Nat.frequently_odd.mono fun _ h ↦ h.neg_one_pow
private lemma high : ∃ᶠ n in atTop, alt n = 1 := Nat.frequently_even.mono fun _ h ↦ h.neg_one_pow

private lemma alt_bounds : liminf alt atTop = -1 ∧ limsup alt atTop = 1 := by
  have hu : BddAbove (range alt) := ⟨1,fun _ ⟨n,hn⟩ ↦ hn ▸ (abs_le.mp (unit n).le).2⟩
  have hl : BddBelow (range alt) := ⟨-1,fun _ ⟨n,hn⟩ ↦ hn ▸ (abs_le.mp (unit n).le).1⟩
  exact ⟨le_antisymm
    (liminf_le_of_frequently_le (low.mono fun _ h ↦ h.le) hl.isBoundedUnder_of_range)
    (le_liminf_of_le hu.isBoundedUnder_of_range.isCoboundedUnder_ge
      (.of_forall fun n ↦ (abs_le.mp (unit n).le).1)),
    le_antisymm (limsup_le_of_le hl.isBoundedUnder_of_range.isCoboundedUnder_le
      (.of_forall fun n ↦ (abs_le.mp (unit n).le).2))
      (le_limsup_of_frequently_le (high.mono fun _ h ↦ h.ge) hu.isBoundedUnder_of_range)⟩

-- All of [−1,1], not merely the two ordinary subsequential limits, is attainable.
example (L : ℝ) : (∃ e : Equiv.Perm ℕ, Tendsto (cesaroMean (alt ∘ e)) atTop (𝓝 L)) ↔
    -1 ≤ L ∧ L ≤ 1 := by
  rw [exists_perm_cesaro_iff alt ⟨1,fun n ↦ (unit n).le⟩, alt_bounds.1, alt_bounds.2, Set.mem_Icc]

-- An interior selection can keep the unnormalized discrepancy under control at every prefix.
example : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, |∑ k ∈ Finset.range n, (alt (f k)-1/3)| ≤ 4/3 := by
  apply exists_subseq_bounded_mean_discrepancy
  · exact low.mono fun n hn ↦ by rw [hn]; constructor <;> norm_num
  · exact high.mono fun n hn ↦ by rw [hn]; constructor <;> norm_num

-- A sequence with increasingly large spikes can still realize a zero arithmetic mean by
-- a permutation of all its terms; no values need be deleted. The normalized spikes are summable.
private def spike (n : ℕ) : ℝ := if Even n then 0 else n
example : (¬ BddAbove (range spike)) ∧ ∃ e : Equiv.Perm ℕ,
    (∀ n ∉ Set.range (fun k : ℕ ↦ k^2), e n = 2*n) ∧
      Summable (fun n : ℕ ↦ |spike (e n)| / ((n:ℝ)+1)) ∧
      Tendsto (cesaroMean (spike ∘ e)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨C,hC⟩; obtain ⟨n,hn⟩ := exists_nat_gt C
    have H := hC (mem_range_self (2*n+1)); simp [spike] at H; linarith [Nat.cast_nonneg (α := ℝ) n]
  · let f (n : ℕ) := 2*n
    have hf : Function.Injective f := by intro i j h; dsimp [f] at h; omega
    have hz (k : ℕ) : spike (f k) = 0 := by simp [f,spike]
    have hi : (Set.range (fun k : ℕ ↦ k^2)).Infinite :=
      infinite_range_of_injective (StrictMono.nat_pow (by decide : 2 ≠ 0) strictMono_id).injective
    obtain ⟨e,hfix,hs,hm⟩ := exists_perm_cesaro_of_injective spike f hf _ hi (L := 0) (by
      apply tendsto_const_nhds.congr; intro n
      simp [cesaroMean,hz])
    exact ⟨e,hfix,by simpa [hz] using hs,hm⟩

-- Two finite cluster points still interpolate even with an unbounded third residue class.
example : let z (n : ℕ) : ℝ := if n % 3 = 0 then -2 else if n % 3 = 1 then 5 else n
    ∀ L ∈ Set.Icc (-2:ℝ) 5, ∃ e : Equiv.Perm ℕ, Tendsto (cesaroMean (z ∘ e)) atTop (𝓝 L) := by
  intro z L hL
  apply exists_perm_cesaro_of_cluster_points z _ _ hL
  · apply mapClusterPt_iff_frequently.mpr; intro U hU; apply frequently_atTop.mpr
    intro n; refine ⟨3*n,by omega,?_⟩; simpa [z] using mem_of_mem_nhds hU
  · apply mapClusterPt_iff_frequently.mpr; intro U hU; apply frequently_atTop.mpr
    intro n; refine ⟨3*n+1,by omega,?_⟩; simpa [z] using mem_of_mem_nhds hU

-- When the interval collapses to one point, there is a unique attainable mean even if
-- the original sequence never takes its limit as a value.
example : ∃! L : ℝ, ∃ e : Equiv.Perm ℕ,
    Tendsto (cesaroMean ((fun n : ℕ ↦ 1/((n:ℝ)+1)) ∘ e)) atTop (𝓝 L) := by
  let y (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hy : Tendsto y atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∃ C, ∀ k, |y k| ≤ C := by
    obtain ⟨M,hM⟩ := hy.abs.bddAbove_range; exact ⟨M,fun n ↦ hM (mem_range_self n)⟩
  have H (L : ℝ) := exists_perm_cesaro_iff y hb L
  refine ⟨0,(H 0).mpr ?_,?_⟩
  · simp [hy.liminf_eq,hy.limsup_eq]
  · intro L h; have hh := (H L).mp h; simpa [hy.liminf_eq,hy.limsup_eq] using hh

-- The infinite reserve in the completion theorem cannot be replaced by a finite one.
-- If a permutation eventually used only even values, it would miss arbitrarily large odd ones.
example : ¬ ∃ e : Equiv.Perm ℕ, ∀ᶠ n in atTop, e n = 2*n := by
  rintro ⟨e,he⟩
  have ht : Tendsto e.symm atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using e.symm.injective.tendsto_cofinite
  have h := Nat.frequently_odd.and_eventually (ht.eventually he)
  obtain ⟨k,hk,hh⟩ := h.exists; rw [e.apply_symm_apply] at hh
  have hEven : Even k := ⟨e.symm k,by omega⟩
  exact (Nat.not_even_iff_odd.mpr hk) hEven

end RearrangedMeanLimitsTest
