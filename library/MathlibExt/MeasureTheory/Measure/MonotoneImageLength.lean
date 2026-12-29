/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.MeasureTheory.Measure.Lebesgue.CantorFunction
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Outer lengths of images under monotone functions

For a continuous nondecreasing real function, the outer length of an image equals the
Lebesgue–Stieltjes outer measure of the original set. Flat intervals do not require an
injectivity assumption: only countably many values have multiple preimages. In particular,
outer lengths of images add under nonnegative weighted sums of such functions.
-/

public section

open Set Function MeasureTheory
open scoped NNReal ENNReal

namespace MonotoneImageLength

private theorem image_disjoint_ae {f : ℝ → ℝ} (hf : Monotone f) {s t : Set ℝ} (hd : Disjoint s t) :
    AEDisjoint volume (f '' s) (f '' t) := by
  apply measure_mono_null _ (hf.countable_setOfPred_two_preimages.measure_zero volume)
  rintro z ⟨⟨x, hx, hfx⟩, y, hy, hfy⟩
  have hne : x ≠ y := fun e => disjoint_left.mp hd hx (e ▸ hy)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, y, h, hfx, hfy⟩
  · exact ⟨y, x, h, hfy, hfx⟩

private theorem on_borel (f : StieltjesFunction ℝ) (hf : Continuous f) :
    ∀ s : Set ℝ, MeasurableSet s → volume (f '' s) = f.measure s := by
  let m (s : Set ℝ) (_ : MeasurableSet s) := volume (f '' s)
  have h0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  have hu {s : ℕ → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) :
      m (⋃ i, s i) (MeasurableSet.iUnion hs) = ∑' i, m (s i) (hs i) := by
    change volume (f '' ⋃ i, s i) = ∑' i, volume (f '' s i)
    rw [image_iUnion]
    exact measure_iUnion₀ (fun i j hij => image_disjoint_ae f.mono (hd hij))
      (fun i => ((hs i).image_of_monotoneOn (f.mono.monotoneOn _)).nullMeasurableSet)
  let μ := Measure.ofMeasurable m h0 (fun {_} hs hd => hu hs hd)
  have hm (s : Set ℝ) (hs : MeasurableSet s) : μ s = volume (f '' s) :=
    Measure.ofMeasurable_apply s hs
  have he : f.measure = μ := by
    apply Measure.ext_of_Icc; intro a b hab
    rw [hm _ measurableSet_Icc, hf.continuousOn.image_Icc_of_monotoneOn hab (f.mono.monotoneOn _),
      Real.volume_Icc, f.measure_Icc, hf.continuousAt.continuousWithinAt.leftLim_eq]
  exact fun s hs => he ▸ (hm s hs).symm

/-- **Outer length of every image agrees with Stieltjes measure exactly for continuous maps.**
Let $f:\mathbb R\to\mathbb R$ be nondecreasing and right-continuous, and let $\mu_f$ be its
Lebesgue–Stieltjes measure. The Lebesgue outer measure of $f(S)$ equals $\mu_f(S)$ for every
subset $S$ of the real line if and only if $f$ is continuous. The sets need not be measurable,
and $f$ may have flat intervals.

Source: proved here. -/
theorem image_measure_iff (f : StieltjesFunction ℝ) :
    (∀ s : Set ℝ, volume (f '' s) = f.measure s) ↔ Continuous f := by
  constructor
  · intro h; apply continuous_iff_continuousAt.mpr; intro x
    rw [f.mono.continuousAt_iff_leftLim_eq_rightLim, f.rightLim_eq]
    have hx := (h {x}).symm
    rw [f.measure_singleton, image_singleton, measure_singleton, ENNReal.ofReal_eq_zero,
      sub_nonpos] at hx
    exact le_antisymm (f.mono.leftLim_le le_rfl) hx
  · intro hf s; have hb := on_borel f hf
    let t := toMeasurable volume (f '' s)
    apply le_antisymm
    · calc volume (f '' s) ≤ volume (f '' toMeasurable f.measure s) :=
             measure_mono (image_mono (subset_toMeasurable ..))
        _ = f.measure (toMeasurable f.measure s) := hb _ (measurableSet_toMeasurable ..)
        _ = _ := measure_toMeasurable _
    · calc f.measure s ≤ f.measure (f ⁻¹' t) :=
             measure_mono (image_subset_iff.mp (subset_toMeasurable ..))
        _ = volume (f '' f ⁻¹' t) := (hb _ (hf.measurable (measurableSet_toMeasurable ..))).symm
        _ ≤ volume t := measure_mono (image_preimage_subset ..)
        _ = _ := measure_toMeasurable _

/-- **Outer lengths add under weighted sums of monotone maps.**
Let $f,g:\mathbb R\to\mathbb R$ be continuous and nondecreasing, and let $t\ge0$.
For any subset $S$ of the real line, the outer length of $\{f(x)+t g(x):x\in S\}$ equals the
outer length of $f(S)$ plus $t$ times the outer length of $g(S)$, with $0\cdot\infty=0$.

Source: proved here. -/
theorem weighted_image {f g : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f) (hg : Continuous g)
    (hn : Monotone g) (t : ℝ≥0) (s : Set ℝ) :
    volume ((fun x => f x + t * g x) '' s) = volume (f '' s) + (t : ℝ≥0∞) * volume (g '' s) := by
  let F : StieltjesFunction ℝ := ⟨f, hm, fun x => hf.continuousAt.continuousWithinAt⟩
  let G : StieltjesFunction ℝ := ⟨g, hn, fun x => hg.continuousAt.continuousWithinAt⟩
  have h := (image_measure_iff (F + t • G)).mpr (hf.add (continuous_const.mul hg)) s
  rw [StieltjesFunction.measure_add, StieltjesFunction.measure_smul, add_apply,
    Measure.coe_nnreal_smul_apply, ← (image_measure_iff F).mpr hf,
    ← (image_measure_iff G).mpr hg] at h
  exact h

/-- **A Cantor stretch assigns a prescribed length to the Cantor set.**
Let $C$ be the middle-thirds Cantor set and $F$ its Cantor staircase on $[0,1]$. For every
$t\ge0$, $x\mapsto x+tF(x)$ is continuous and strictly increasing on $[0,1]$, maps that
interval bijectively onto $[0,1+t]$, and maps $C$ to a set of Lebesgue measure exactly $t$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.12(c,d), p. 116. The exercise takes $t=1$ and asks for positive image measure; the exact
length for all $t\ge0$ is proved here. -/
theorem cantor_stretch (t : ℝ≥0) :
    let ψ (x : ℝ) := x + t * cantorFunction x
    ContinuousOn ψ (Icc 0 1) ∧ StrictMonoOn ψ (Icc 0 1) ∧ BijOn ψ (Icc 0 1) (Icc 0 (1 + (t : ℝ))) ∧
      volume (ψ '' cantorSet) = (t : ℝ≥0∞) := by
  intro ψ
  have hc : Continuous ψ := continuous_id.add (continuous_const.mul continuous_cantorFunction)
  have hm : StrictMono ψ := strictMono_id.add_monotone (monotone_cantorFunction.const_mul t.2)
  have hend := (Icc_eq_Icc_iff (monotone_cantorFunction (zero_le_one' ℝ))).mp
    ((continuous_cantorFunction.continuousOn.image_Icc_of_monotoneOn zero_le_one
      (monotone_cantorFunction.monotoneOn _)).symm.trans image_cantorFunction_Icc)
  have hi : ψ '' Icc 0 1 = Icc 0 (1 + (t : ℝ)) := by
    rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotone.monotoneOn _)]
    simp [ψ, hend.1, hend.2]
  refine ⟨hc.continuousOn, hm.strictMonoOn _, hi ▸ hm.injective.bijOn_image, ?_⟩
  simpa [ψ, volume_cantorSet, image_cantorFunction_cantorSet, Real.volume_Icc] using
    weighted_image continuous_id monotone_id continuous_cantorFunction monotone_cantorFunction t
      cantorSet

end MonotoneImageLength
