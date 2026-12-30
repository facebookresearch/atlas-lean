/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Monotone layer probabilities and their median threshold -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Increasing properties on fixed-size samples -/

section
open Finset

private lemma count_extensions {α : Type*} (U : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (hP : Monotone P) {i j : ℕ} (hij : i ≤ j) :
    ((U.powersetCard i).filter P).card * (U.card - i).choose (j - i) ≤
      ((U.powersetCard j).filter P).card * j.choose i := by
  classical
  apply card_mul_le_card_mul (fun A B : Finset α => A ⊆ B)
  · intro A hA
    obtain ⟨hAU, hAi⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
    have hAP := (mem_filter.mp hA).2
    rw [← hAi, ← card_filter_powersetCard_subset A U j hAU (hAi ▸ hij)]
    apply card_le_card
    intro B hB
    obtain ⟨hBU, hAB⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hBU, hP hAB hAP⟩, hAB⟩
  · intro B hB
    have hBj := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    rw [← hBj, ← card_powersetCard]
    apply card_le_card
    intro A hA
    obtain ⟨hAP, hAB⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨hAB, (mem_powersetCard.mp (mem_filter.mp hAP).1).2⟩

/-- **Monotonicity on feasible uniform layers.** If a property of subsets is preserved by
inclusion, its probability for a uniformly chosen $i$-subset of a finite set $U$ is at most its
probability for a uniformly chosen $j$-subset whenever $i\le j\le |U|$. No monotonicity past the
last feasible layer is asserted.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 1, definition of the
threshold)][kahn2023shamir]. -/
lemma layerDensity_mono {α : Type*} (U : Finset α)
    (P : Finset α → Prop) [DecidablePred P] (hP : Monotone P) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ U.card) :
    (((U.powersetCard i).filter P).card : ℝ) / (U.powersetCard i).card ≤
      (((U.powersetCard j).filter P).card : ℝ) / (U.powersetCard j).card := by
  simp only [card_powersetCard]
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hij.trans hj))
    (by exact_mod_cast Nat.choose_pos hj)]
  norm_cast
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hij)
  rw [Nat.mul_assoc, Nat.choose_mul hij, Nat.mul_left_comm, ← Nat.mul_assoc]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_left (U.card.choose i) (count_extensions U P hP hij)

end

/-! ## The median of a sharp transition on a growing scale -/

section
open Filter Topology

private lemma median_between {p : ℕ → ℝ} {l u : ℕ}
    (hlo : p l < 1 / 2) (hhi : 1 / 2 ≤ p u)
    (hmono : ∀ i ≤ l, p i ≤ p l) :
    l < sInf {i | 1 / 2 ≤ p i} ∧ sInf {i | 1 / 2 ≤ p i} ≤ u := by
  let S := {i | 1 / 2 ≤ p i}
  have hu : u ∈ S := hhi
  have hm : sInf S ∈ S := csInf_mem ⟨u, hu⟩
  exact ⟨lt_of_not_ge fun h => hlo.not_ge (le_trans hm (hmono _ h)), csInf_le' hu⟩

/-- **Locating the first half-probability layer.** Suppose $t_n\to+\infty$, and $p_n(k)$ is
nondecreasing up to a finite cap and zero above it. Assume $p_n(\lfloor(1-d)t_n\rfloor)\to0$ for
every $0<d<1$ and $p_n(\lceil(1+d)t_n\rceil)\to1$ for every $d>0$, with rounding into the
nonnegative integers. The least $k$ with $p_n(k)\ge1/2$, divided by $t_n$, tends to one. An empty
set of indices has natural infimum zero; a zero denominator gives zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 1, Theorem 1.2 and definition of the
threshold)][kahn2023shamir]. -/
lemma median_ratio_of_limits (p : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (cap : ℕ → ℕ) (hcap : ∀ n k, cap n < k → p n k = 0)
    (hmono : ∀ n i j, i ≤ j → j ≤ cap n → p n i ≤ p n j)
    (hlo : ∀ d : ℝ, 0 < d → d < 1 →
      Tendsto (fun n => p n ⌊(1 - d) * t n⌋₊) atTop (𝓝 0))
    (hhi : ∀ d : ℝ, 0 < d → Tendsto (fun n => p n ⌈(1 + d) * t n⌉₊) atTop (𝓝 1)) :
    Tendsto (fun n => ((sInf {i | 1 / 2 ≤ p n i} : ℕ) : ℝ) / t n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (ε / 3) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hdε : d ≤ ε / 3 := min_le_left ..
  filter_upwards [(hlo d hd hd₁).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    (hhi d hd).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    ht.eventually_gt_atTop (1 / d)] with n hL hU ht'
  have ht₀ : 0 < t n := lt_trans (by positivity : 0 < 1 / d) ht'
  have hround : 1 < d * t n := by simpa only [mul_comm] using (div_lt_iff₀ hd).mp ht'
  have hpos : 0 ≤ (1 + d) * t n := by positivity
  have hu : ⌈(1 + d) * t n⌉₊ ≤ cap n := by
    by_contra! h
    rw [hcap _ _ h] at hU
    norm_num at hU
  have hlu : ⌊(1 - d) * t n⌋₊ ≤ ⌈(1 + d) * t n⌉₊ := by
    apply (Nat.floor_lt_ceil_of_lt_of_pos _ (by positivity)).le
    nlinarith
  obtain ⟨hmin, hmax⟩ := median_between hL hU.le (fun i hi => hmono n i _ hi (hlu.trans hu))
  have hl := Nat.lt_of_floor_lt hmin
  have hr := (Nat.cast_le (α := ℝ)).mpr hmax |>.trans_lt (Nat.ceil_lt_add_one hpos)
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht₀]
    nlinarith [mul_le_mul_of_nonneg_right hdε ht₀.le]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ht₀]
    nlinarith [mul_le_mul_of_nonneg_right hdε ht₀.le]

end

end MathlibExt.Combinatorics.Shamir
