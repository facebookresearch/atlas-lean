/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.OeisConjecturesLatticeCountLeThree

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.Statistics.MidpointMedian

/-!
# OEIS conjectures and the median absolute deviation of squares

For the first `n` squares, a block of just over half the indices bounds the median
absolute deviation from above; its open interior bounds it from below. Choosing the
block so that its endpoint deviations have the same limit gives Fried’s constant.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.OeisConjecturesWanted

/-- `b_{1,1}^{(2)} = 4`: the points `(±1, 0)`,
`(0, ±1)`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 2. -/
theorem latticeCountEq_two_one_one : latticeCountEq 2 1 1 = 4 := by
  decide

/-- `a_{1,1}^{(3)} = 7`: the origin and the six unit
vectors `±e_i`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 2. -/
theorem latticeCountLe_three_one_one : latticeCountLe 3 1 1 = 7 := by
  decide

/-- Source-local helper for Theorem 8, not a general
median API (it lives in this paper's namespace; the
repository's canonical median is the measure-theoretic
`ProbabilityTheory.IsMedian`): the median of a finite list of
rationals, counted with multiplicity, i.e. the middle
element of the sorted list for odd length and the mean of
the two middle elements for even length (`0` for the
empty list). It depends only on the multiset of entries
(`listMedian_perm`).

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 5 (the median used in the
median absolute deviation, Hoaglin, Mosteller and
Tukey, p. 291). -/
def listMedian (l : List ℚ) : ℚ :=
  let s := l.insertionSort (· ≤ ·)
  (s.getD ((s.length - 1) / 2) 0 + s.getD (s.length / 2) 0) / 2

/-- `listMedian` depends only on the multiset of entries.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 5 (median of a multiset). -/
theorem listMedian_perm {l l' : List ℚ} (h : l.Perm l') :
    listMedian l = listMedian l' := by
  have : l.insertionSort (· ≤ ·) = l'.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
      (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ l).trans (h.trans (List.perm_insertionSort _ l').symm))
  simp only [listMedian, this]

/-- The median of a one-element list is its entry.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 5. -/
theorem listMedian_singleton (a : ℚ) : listMedian [a] = a := by
  simp [listMedian]

/-- `median {1, 9, 4} = 4`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 5. -/
theorem listMedian_odd_example : listMedian [1, 9, 4] = 4 := by
  norm_num [listMedian, List.insertionSort_cons, List.orderedInsert_cons]

/-- `median {16, 1, 9, 4} = 13/2`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 5. -/
theorem listMedian_even_example : listMedian [16, 1, 9, 4] = 13 / 2 := by
  norm_num [listMedian, List.insertionSort_cons, List.orderedInsert_cons]

open Filter
open scoped Topology

-- Identify the paper's rational-list convention with the real multiset midpoint median.
private theorem cast_listMedian (l : List ℚ) :
    (listMedian l : ℝ) = ((l.map ((↑) : ℚ → ℝ) : List ℝ) : Multiset ℝ).midpointMedian := by
  let s := l.insertionSort (· ≤ ·)
  have hp : (↑(s.map ((↑) : ℚ → ℝ)) : Multiset ℝ) = ↑(l.map ((↑) : ℚ → ℝ)) :=
    Quotient.sound ((List.perm_insertionSort _ l).map _)
  have hs : (s.map ((↑) : ℚ → ℝ)).Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_insertionSort (· ≤ ·) l).imp fun h => Rat.cast_le.mpr h
  have hget (o : Option ℚ) : (o.map ((↑) : ℚ → ℝ)).getD 0 = (o.getD 0 : ℚ) := by
    cases o <;> simp
  rw [← hp, Multiset.midpointMedian_eq_sorted, Multiset.coe_sort, List.mergeSort_eq_self _ hs]
  simp [s, listMedian, List.getD_eq_getElem?_getD, hget]

private noncomputable def sampleMedian (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ((Finset.range n).val.map g).midpointMedian

private theorem normalize_sample (n : ℕ) (f : ℕ → ℚ) :
    (listMedian ((List.range n).map f) : ℝ) / (n : ℝ) ^ 2 =
      sampleMedian n (fun k => (f k : ℝ) / (n : ℝ) ^ 2) := by
  rw [div_eq_inv_mul, cast_listMedian, ← Multiset.midpointMedian_map_mul]
  simp [sampleMedian, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    List.map_map, Function.comp_def, div_eq_inv_mul]

private theorem sampleMedian_bounds {n : ℕ} (g : ℕ → ℝ) {a b : ℝ}
    (ha : 2 * ((Finset.range n).filter (fun k => g k < a)).card < n)
    (hb : n < 2 * ((Finset.range n).filter (fun k => g k ≤ b)).card) :
    sampleMedian n g ∈ Set.Icc a b := by
  let s := (Finset.range n).val.map g
  have hc (t : ℝ) : (s.filter (· ≤ t)).card =
      ((Finset.range n).filter (fun k => g k ≤ t)).card := by
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  have hn : s.card = n := by simp [s]
  have h (t : ℝ) (ht : t < a) : s.midpointMedian ∈ Set.Ioc t b := by
    apply Multiset.midpointMedian_mem_Ioc
    · rw [hc, hn]
      have hs : (Finset.range n).filter (fun k => g k ≤ t) ⊆
          (Finset.range n).filter (fun k => g k < a) := by
        intro k hk
        obtain ⟨hkn, hkt⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hkn, hkt.trans_lt ht⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)) ha
    · rwa [hc, hn]
  exact ⟨le_of_not_gt fun hlt => (lt_irrefl _) (h _ hlt).1, (h (a - 1) (by linarith)).2⟩

private def square (k : ℕ) : ℚ := ((k + 1 : ℕ) : ℚ) ^ 2

private noncomputable def grid (n j : ℕ) : ℝ := ((j : ℝ) / n) ^ 2

private theorem grid_mono (n : ℕ) : Monotone (grid n) := by
  intro i j hij
  exact pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ) / n)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)) 2

private noncomputable def center (n : ℕ) : ℝ :=
  (listMedian ((List.range n).map square) : ℝ) / (n : ℝ) ^ 2

private theorem center_bounds {n : ℕ} (hn : 0 < n) :
    center n ∈ Set.Icc (grid n (n / 2)) (grid n (n / 2 + 1)) := by
  rw [center, normalize_sample]
  have hsq (k : ℕ) : (square k : ℝ) / (n : ℝ) ^ 2 = grid n (k + 1) := by
    simp [square, grid, div_pow]
  simp only [hsq]
  apply sampleMedian_bounds
  · have hs : (Finset.range n).filter (fun k => grid n (k + 1) < grid n (n / 2)) ⊆
        Finset.range (n / 2 - 1) := by
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      have : k + 1 < n / 2 := lt_of_not_ge fun h' => h.not_ge (grid_mono n h')
      exact Finset.mem_range.mpr (by omega)
    have h := Finset.card_le_card hs
    rw [Finset.card_range] at h
    omega
  · have hs : Finset.range (n / 2 + 1) ⊆
        (Finset.range n).filter (fun k => grid n (k + 1) ≤ grid n (n / 2 + 1)) := by
      intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), grid_mono n (by omega)⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_range] at h
    omega

-- On the closed block the deviation is at most the larger endpoint difference.
-- Below the smaller difference only the open block can contribute observations.
private theorem block_bounds {n p : ℕ} (hfit : p + n / 2 < n) (m : ℝ) :
    let left := m - grid n (p + 1)
    let right := grid n (p + n / 2 + 1) - m
    sampleMedian n (fun k => |grid n (k + 1) - m|) ∈
      Set.Icc (min left right) (max left right) := by
  dsimp only
  apply sampleMedian_bounds
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card (t :=
        Finset.Ioo p (p + n / 2)) ?_))
    · rw [Nat.card_Ioo]
      omega
    · intro k hk
      have h := lt_min_iff.mp (Finset.mem_filter.mp hk).2
      apply Finset.mem_Ioo.mpr
      constructor
      · by_contra! hle
        have hsq := grid_mono n (Nat.succ_le_succ hle)
        linarith only [h.1, hsq, neg_le_abs (grid n (k + 1) - m)]
      · by_contra! hle
        have hsq := grid_mono n (Nat.succ_le_succ hle)
        linarith only [h.2, hsq, le_abs_self (grid n (k + 1) - m)]
  · apply lt_of_lt_of_le (b := 2 * (Finset.Icc p (p + n / 2)).card) ?_
      (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    · rw [Nat.card_Icc]
      omega
    · intro k hk
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), abs_le.mpr ⟨?_, ?_⟩⟩
      · have hsq := grid_mono n (Nat.succ_le_succ hl)
        linarith only [hsq, le_max_left (m - grid n (p + 1)) (grid n (p + n / 2 + 1) - m)]
      · exact (sub_le_sub_right (grid_mono n (Nat.succ_le_succ hr)) m).trans (le_max_right _ _)

private theorem half_ratio : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := 1 / ((2 : ℕ) : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] at h
  simpa only [Nat.cast_ofNat] using h

private theorem succ_ratio {u : ℕ → ℕ} {x : ℝ}
    (h : Tendsto (fun n => (u n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n => ((u n + 1 : ℕ) : ℝ) / n) atTop (𝓝 x) := by
  simpa [add_div] using h.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)

private theorem center_limit : Tendsto center atTop (𝓝 (1 / 4)) := by
  have hl : Tendsto (fun n => grid n (n / 2)) atTop (𝓝 (1 / 4)) := by
    simpa only [grid, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using half_ratio.pow 2
  have hr : Tendsto (fun n => grid n (n / 2 + 1)) atTop (𝓝 (1 / 4)) := by
    simpa only [grid, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using (succ_ratio half_ratio).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [eventually_gt_atTop 0] with n hn using (center_bounds hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (center_bounds hn).2

private theorem normalize_deviations (n : ℕ) :
    (listMedian ((List.range n).map fun k => |square k - listMedian ((List.range n).map square)|) :
        ℝ) / (n : ℝ) ^ 2 = sampleMedian n (fun k => |grid n (k + 1) - center n|) := by
  rw [normalize_sample]
  congr 1
  funext k
  simp [square, center, grid, div_pow, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]

/-- **Theorem 8**: with `A_n = {k^2 : 1 ≤ k ≤ n}` and
`a_n = median(|x - median(A_n)| : x ∈ A_n)` its median
absolute deviation (deviations counted with
multiplicity), `a_n / n^2 → √3 / 8`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Theorem 8. -/
theorem tendsto_medianAbsDev_squares :
    Filter.Tendsto
      (fun n : ℕ =>
        ((listMedian ((List.range n).map fun k =>
            |((k + 1 : ℕ) : ℚ) ^ 2 -
              listMedian ((List.range n).map fun j => ((j + 1 : ℕ) : ℚ) ^ 2)|) : ℚ) : ℝ) /
          (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.sqrt 3 / 8)) := by
  change Tendsto (fun n : ℕ => (listMedian ((List.range n).map fun k =>
    |square k - listMedian ((List.range n).map square)|) : ℝ) / (n : ℝ) ^ 2) _ _
  simp_rw [normalize_deviations]
  let a := (Real.sqrt 3 - 1) / 4
  have ha : 0 ≤ a := by
    have hs := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
    rw [Real.sqrt_one] at hs
    dsimp [a]
    linarith
  let p (n : ℕ) := ⌊a * n⌋₊
  have hp : Tendsto (fun n => (p n : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => ((p n + n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (a + 1 / 2)) := by
    simpa only [Nat.cast_add, add_div] using hp.add half_ratio
  have hfit : ∀ᶠ n in atTop, p n + n / 2 < n := by
    have ha' : a + 1 / 2 < 1 := by
      dsimp [a]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sq_nonneg (Real.sqrt 3 - 2)]
    filter_upwards [hq.eventually_lt_const ha', eventually_gt_atTop 0] with n hn hn0
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hn0)).mp hn
  -- The normalized block is [a, a + 1/2]; its endpoint squares straddle 1/4 symmetrically.
  have he : 1 / 4 - a ^ 2 = Real.sqrt 3 / 8 ∧ (a + 1 / 2) ^ 2 - 1 / 4 = Real.sqrt 3 / 8 := by
    dsimp [a]
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hl : Tendsto (fun n => center n - grid n (p n + 1)) atTop (𝓝 (Real.sqrt 3 / 8)) := by
    simpa only [grid, he.1] using center_limit.sub ((succ_ratio hp).pow 2)
  have hr : Tendsto (fun n => grid n (p n + n / 2 + 1) - center n) atTop (𝓝 (Real.sqrt 3 / 8)) := by
    simpa only [grid, he.2] using ((succ_ratio hq).pow 2).sub center_limit
  have hlow := hl.min hr
  have hhigh := hl.max hr
  rw [min_self] at hlow
  rw [max_self] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [hfit] with n hn using (block_bounds hn (center n)).1
  · filter_upwards [hfit] with n hn using (block_bounds hn (center n)).2

end MathlibExt.NumberTheory.OeisConjecturesWanted
