/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Real

/-!
# Length of a neighborhood of the ternary Cantor set

The closed $r$-neighborhood of the middle-thirds Cantor set fills the outer interval when
$r\ge 1/6$. At smaller positive radii its length is piecewise affine in $r$, with a formula
at every ternary scale, including the radii where adjacent interval pieces share an endpoint.
-/

public section

open Set Metric MeasureTheory

namespace CantorTubeVolume

private noncomputable abbrev third (t x : ℝ) := (t + x) / 3

private theorem step (n : ℕ) : preCantorSet (n + 1) =
    third 0 '' preCantorSet n ∪ third 2 '' preCantorSet n := by simp [third]

private theorem inj (t : ℝ) : Function.Injective (third t) := by
  intro x y h; dsimp [third] at h; linarith

private theorem interval_image (t a h : ℝ) : third t '' Icc a (a + h) =
    Icc (third t a) (third t a + h / 3) := by
  ext x; constructor
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩; constructor <;> dsimp [third] <;> linarith
  · rintro ⟨hx, hx'⟩; dsimp [third] at hx hx'
    exact ⟨3 * x - t, ⟨by linarith, by linarith⟩, by dsimp [third]; ring⟩

private theorem real_image (t : ℝ) (S : Set ℝ) :
    volume.real (third t '' S) = volume.real S / 3 := by
  have he : third t '' S = (fun x : ℝ => 3 * x) ⁻¹' ((fun y => -t + y) ⁻¹' S) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; change -t + 3 * ((t + y) / 3) ∈ S; convert hy using 1; ring
    · intro hx; exact ⟨-t + 3 * x, hx, by dsimp [third]; ring⟩
  rw [he, measureReal_def, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]
  norm_num; ring

private theorem halves_volume {S : Set ℝ} (hc : IsCompact S) (hs : S ⊆ Icc (-(1 / 2)) (3 / 2)) :
    volume.real (third 0 '' S ∪ third 2 '' S) = (2 / 3) * volume.real S := by
  have hK (t : ℝ) : IsCompact (third t '' S) :=
    hc.image (show Continuous (fun x : ℝ => (t + x) / 3) by fun_prop)
  have hnull : AEDisjoint volume (third 0 '' S) (third 2 '' S) := by
    apply measure_mono_null (t := {(1 / 2 : ℝ)}) _ (measure_singleton _)
    rintro x ⟨⟨y, hy, he⟩, ⟨z, hz, he'⟩⟩; change x = 1 / 2
    dsimp [third] at he he'; linarith [(hs hy).2, (hs hz).1]
  rw [measureReal_union₀ (hK 2).isClosed.measurableSet.nullMeasurableSet hnull
    (hK 0).measure_ne_top (hK 2).measure_ne_top, real_image, real_image]; ring

/-- **Intervals and exact length of each ternary Cantor stage.**
For $n\ge0$, the $n$th middle-thirds Cantor stage $C_n$ is a union of $2^n$ closed intervals
of length $3^{-n}$ with distinct left endpoints. Its Lebesgue measure is $(2/3)^n$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.10(a–b), p. 115, asks for the finite interval representation and the stage's outer
measure for the sets of Example 10.3.8. The exact endpoint count and interval lengths are
made explicit here. -/
theorem stage_profile (n : ℕ) :
    (∃ A : Finset ℝ, A.card = 2 ^ n ∧
      preCantorSet n = ⋃ a ∈ A, Icc a (a + (1 / 3 : ℝ) ^ n)) ∧
      volume.real (preCantorSet n) = (2 / 3 : ℝ) ^ n := by
  classical
  induction n with
  | zero => exact ⟨⟨{0}, by simp, by simp⟩, by norm_num [Real.volume_real_Icc]⟩
  | succ n ih =>
    obtain ⟨⟨A, hcard, hA⟩, hvol⟩ := ih
    let h := (1 / 3 : ℝ) ^ n
    have hp : 0 ≤ h := by dsimp [h]; positivity
    have ha {a : ℝ} (hmem : a ∈ A) : a ∈ Icc (0 : ℝ) 1 := by
      apply preCantorSet_subset_unitInterval (n := n); rw [hA]
      exact mem_iUnion₂.mpr ⟨a, hmem, le_rfl, by change a ≤ a + h; linarith⟩
    have disj : Disjoint (A.image (third 0)) (A.image (third 2)) := by
      rw [Finset.disjoint_left]; intro x hx hx'
      obtain ⟨a, hmem, he⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hmem', he'⟩ := Finset.mem_image.mp hx'
      dsimp [third] at he he'; linarith [(ha hmem).2, (ha hmem').1]
    have part (t : ℝ) : third t '' preCantorSet n =
        ⋃ a ∈ A.image (third t), Icc a (a + (1 / 3 : ℝ) ^ (n + 1)) := by
      rw [hA]; simp only [image_iUnion, interval_image]; ext x
      simp only [mem_iUnion, Finset.mem_image, exists_prop, pow_succ, ← div_eq_mul_one_div]
      constructor
      · rintro ⟨a, ha, hx⟩; exact ⟨third t a, ⟨a, ha, rfl⟩, hx⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ha, hx⟩
    refine ⟨⟨A.image (third 0) ∪ A.image (third 2), ?_, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ (inj 0),
        Finset.card_image_of_injective _ (inj 2), hcard, pow_succ]; omega
    · rw [step, part, part]; ext x
      simp only [mem_union, mem_iUnion, Finset.mem_union, exists_prop]; grind
    · have hc := isCompact_Icc.of_isClosed_subset (isClosed_preCantorSet n)
        preCantorSet_subset_unitInterval
      rw [step, halves_volume hc, hvol, pow_succ']
      intro x hx
      exact ⟨by linarith [(preCantorSet_subset_unitInterval hx).1],
        by linarith [(preCantorSet_subset_unitInterval hx).2]⟩

private theorem one_mem : (1 : ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr; intro n
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

private theorem near {r x : ℝ} (hr : 0 ≤ r) :
    x ∈ cthickening r cantorSet ↔ ∃ y ∈ cantorSet, y - r ≤ x ∧ x ≤ y + r := by
  rw [isCompact_cantorSet.cthickening_eq_biUnion_closedBall hr]
  simp only [mem_iUnion, Real.closedBall_eq_Icc, mem_Icc, exists_prop]

private theorem limits {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ cthickening r cantorSet) :
    -r ≤ x ∧ x ≤ 1 + r := by
  obtain ⟨y, hy, hl, hu⟩ := (near hr).mp hx
  exact ⟨by linarith [(cantorSet_subset_unitInterval hy).1],
    by linarith [(cantorSet_subset_unitInterval hy).2]⟩

/-- **Threshold for the closed Cantor neighborhood to fill its outer interval.**
For $r\ge0$, the points of the real line within distance $r$ of the middle-thirds Cantor
set form the entire interval $[-r,1+r]$ if and only if $r\ge1/6$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.10, p. 115, asks about the Cantor construction and its measure. The exact filling
threshold for its closed neighborhood is derived here. -/
theorem fill_iff {r : ℝ} (hr : 0 ≤ r) : cthickening r cantorSet = Icc (-r) (1 + r) ↔ 1 / 6 ≤ r := by
  constructor
  · intro he
    have hc : (1 / 2 : ℝ) ∈ cthickening r cantorSet := by rw [he]; constructor <;> linarith
    obtain ⟨y, hy, hl, hu⟩ := (near hr).mp hc
    rw [cantorSet_eq_union_halves] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
      linarith [(cantorSet_subset_unitInterval hz).1, (cantorSet_subset_unitInterval hz).2]
  · intro h; apply Subset.antisymm (fun _ hx => limits hr hx)
    rintro x ⟨hl, hu⟩; apply (near hr).mpr
    by_cases h0 : x ≤ r
    · exact ⟨0, zero_mem_cantorSet, by linarith, by linarith⟩
    have hthird : (1 / 3 : ℝ) ∈ cantorSet := cantorSet_eq_union_halves ▸ Or.inl ⟨1, one_mem, rfl⟩
    by_cases h1 : x ≤ 1 / 3 + r
    · exact ⟨1 / 3, hthird, by linarith, h1⟩
    have htwo : (2 / 3 : ℝ) ∈ cantorSet := by
      rw [cantorSet_eq_union_halves]; exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩
    by_cases h2 : x ≤ 2 / 3 + r
    · exact ⟨2 / 3, htwo, by linarith, h2⟩
    exact ⟨1, one_mem, by linarith, hu⟩

private theorem tube_step {r : ℝ} (hr : 0 ≤ r) :
    cthickening r cantorSet = third 0 '' cthickening (3 * r) cantorSet ∪
      third 2 '' cthickening (3 * r) cantorSet := by
  have h3 : 0 ≤ 3 * r := by positivity
  have part (t : ℝ) (x : ℝ) : x ∈ third t '' cthickening (3 * r) cantorSet ↔
      ∃ y ∈ cantorSet, third t y - r ≤ x ∧ x ≤ third t y + r := by
    constructor
    · rintro ⟨z, hz, rfl⟩; obtain ⟨y, hy, hl, hu⟩ := (near h3).mp hz
      exact ⟨y, hy, by dsimp [third]; linarith, by dsimp [third]; linarith⟩
    · rintro ⟨y, hy, hl, hu⟩; dsimp [third] at hl hu
      exact ⟨3 * x - t, (near h3).mpr ⟨y, hy, by linarith, by linarith⟩, by dsimp [third]; ring⟩
  ext x; rw [near hr, mem_union, part, part]; constructor
  · rintro ⟨y, hy, hl, hu⟩; rw [cantorSet_eq_union_halves] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨z, hz, by simpa [third] using hl, by simpa [third] using hu⟩
    · exact Or.inr ⟨z, hz, hl, hu⟩
  · rintro (⟨z, hz, hl, hu⟩ | ⟨z, hz, hl, hu⟩)
    · refine ⟨third 0 z, ?_, hl, hu⟩; rw [cantorSet_eq_union_halves]
      exact Or.inl ⟨z, hz, by simp [third]⟩
    · refine ⟨third 2 z, ?_, hl, hu⟩; rw [cantorSet_eq_union_halves]; exact Or.inr ⟨z, hz, rfl⟩

/-- **Exact length of the closed Cantor neighborhood on each ternary scale.**
Let $C$ be the middle-thirds Cantor set in the real line. For a nonnegative integer $n$ and a radius
$r$ with $1/6\le 3^n r\le 1/2$, the Lebesgue measure of its closed $r$-neighborhood is
$(2/3)^n+2^{n+1}r$, including the radii at which adjacent interval pieces share an endpoint.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.10(b–c), p. 115, concerns the measures of the construction stages and the limiting set.
The positive-radius neighborhood formula is derived here. -/
theorem tube_length (n : ℕ) {r : ℝ} (hl : 1 / 6 ≤ 3 ^ n * r) (hu : 3 ^ n * r ≤ 1 / 2) :
    volume.real (cthickening r cantorSet) = (2 / 3 : ℝ) ^ n + 2 ^ (n + 1) * r := by
  induction n generalizing r with
  | zero =>
    simp only [pow_zero, one_mul] at hl hu
    rw [(fill_iff (by linarith)).mpr hl, Real.volume_real_Icc_of_le (by linarith)]; norm_num; ring
  | succ n ih =>
    rw [pow_succ, mul_assoc] at hl hu
    have hn : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    have hr : 0 ≤ r := by
      by_contra! h
      have hneg := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hn)
        (show 3 * r ≤ 0 by linarith)
      linarith
    have ht : 3 * r ≤ 1 / 2 := by
      linarith only [hu, mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 3 * r)]
    rw [tube_step hr, halves_volume isCompact_cantorSet.cthickening, ih hl hu, pow_succ (2 / 3 : ℝ),
      pow_succ (2 : ℝ) (n + 1)]
    · ring
    · intro x hx; obtain ⟨h1, h2⟩ := limits (by positivity) hx; constructor <;> linarith

end CantorTubeVolume
