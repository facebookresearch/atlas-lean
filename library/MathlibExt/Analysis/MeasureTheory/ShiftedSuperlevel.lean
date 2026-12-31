/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Geometry.SymmetricMahlerVolume.SymmetricMahlerVolumeBound

/-!
# Superlevel sets after a real shift

The comparison uses the completed Lebesgue σ-algebra on the domain and the Borel σ-algebra
on the extended nonnegative reals. Subtraction takes place in the extended reals, so negative
shifts are allowed and an infinite value stays infinite.

## Main results

* `MeasureTheory.volume_superlevel_le_volume_shifted_superlevel`: if a measurable function
  $f : E \to [0, \infty]$ on a Lebesgue measurable set $E \subseteq \mathbb{R}^n$ vanishes on
  a subset of volume at least $|E| / 2$, then for every $a \in \mathbb{R}$ and $t > 0$,
  $|\{x \in E : f(x) > t\}| \le |\{x \in E : |f(x) - a| > t / 2\}|$.

## References

* [J. Kinnunen, *Sobolev Spaces* (Aalto University, 2026, §5.3, Lemma 5.26,
  p. 137)][kinnunen2026sobolev] (not read; unverified).
-/

open OpenProblem30000631 (euclideanVolume)
open scoped ENNReal

namespace MeasureTheory

/-- **Superlevel comparison for a function with a large zero set.** Let $E$ be a Lebesgue
measurable subset of $\mathbb R^n$ and $f : E \to [0,\infty]$ a measurable function. Write
$|\cdot|$ for Lebesgue volume. If $|\{x \in E : f(x) = 0\}| \ge |E|/2$, then for every
$a \in \mathbb R$ and every real $t > 0$,

$$
|\{x \in E : f(x) > t\}| \le |\{x \in E : |f(x) - a| > t/2\}|.
$$

Here $|+\infty - a| = +\infty$. When $|E|$ is infinite, the zero set must have infinite
volume as well.

Source: [J. Kinnunen, *Sobolev Spaces* (Aalto University, 2026, §5.3, Lemma 5.26,
p. 137)][kinnunen2026sobolev] (not read; unverified). -/
theorem volume_superlevel_le_volume_shifted_superlevel {n : ℕ}
    {E : Set (NullMeasurableSpace (Fin n → ℝ) volume)} (hE : MeasurableSet E)
    {f : E → ℝ≥0∞} (hf : Measurable f)
    (hzero : euclideanVolume E / 2 ≤ euclideanVolume (Subtype.val '' {x : E | f x = 0}))
    (a t : ℝ) (ht : 0 < t) :
    euclideanVolume (Subtype.val '' {x : E | ENNReal.ofReal t < f x}) ≤
      euclideanVolume (Subtype.val ''
        {x : E | ENNReal.ofReal (t / 2) < ((f x : EReal) - a).abs}) := by
  let μ : Measure (Fin n → ℝ) := volume
  let S : Set (NullMeasurableSpace (Fin n → ℝ) volume) :=
    Subtype.val '' {x : E | ENNReal.ofReal t < f x}
  let Z : Set (NullMeasurableSpace (Fin n → ℝ) volume) :=
    Subtype.val '' {x : E | f x = 0}
  let R : Set (NullMeasurableSpace (Fin n → ℝ) volume) :=
    Subtype.val '' {x : E | ENNReal.ofReal (t / 2) < ((f x : EReal) - a).abs}
  change μ S ≤ μ R
  change μ E / 2 ≤ μ Z at hzero
  by_cases ha : a ≤ t / 2
  · refine measure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change ENNReal.ofReal (t / 2) < ((f x : EReal) - a).abs
    cases hfx : f x with
    | top =>
      simp [ENNReal.ofReal_lt_top]
    | coe r =>
      have hr : t < (r : ℝ) := by
        simp only [Set.mem_ofPred_eq, hfx] at hx
        exact (ENNReal.ofReal_lt_coe_iff ht.le).mp hx
      have hdiff : t / 2 < (r : ℝ) - a := by linarith
      have habs : t / 2 < |(r : ℝ) - a| := lt_of_lt_of_le hdiff (le_abs_self _)
      change ENNReal.ofReal (t / 2) < (((r : ℝ) : EReal) - (a : EReal)).abs
      rw [← EReal.coe_sub, EReal.abs_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr habs
  · push Not at ha
    have hZR : Z ⊆ R := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      change ENNReal.ofReal (t / 2) < ((f x : EReal) - a).abs
      have hfx : f x = 0 := hx
      rw [hfx]
      change ENNReal.ofReal (t / 2) < (((0 : ℝ) : EReal) - (a : EReal)).abs
      rw [← EReal.coe_sub, EReal.abs_def]
      have habs : t / 2 < |(0 : ℝ) - a| := by
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
        exact ha
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr habs
    have hSZ : μ S ≤ μ Z := by
      by_cases hEtop : μ E = ⊤
      · have hZtop : μ Z = ⊤ := by
          rw [hEtop, ENNReal.top_div_of_ne_top (by norm_num)] at hzero
          exact top_le_iff.mp hzero
        rw [hZtop]
        exact le_top
      · have hZsubE : Z ⊆ E := by
          rintro _ ⟨x, _, rfl⟩
          exact x.property
        have hZne : μ Z ≠ ⊤ := ne_top_of_le_ne_top hEtop (measure_mono hZsubE)
        have hdisj : Disjoint S Z := by
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
          have heq : y = x := Subtype.ext hxy
          subst heq
          have hlt : ENNReal.ofReal t < 0 := by
            simp only [Set.mem_ofPred_eq] at hx hy
            rwa [hy] at hx
          exact not_lt_of_ge zero_le hlt
        let S₀ : Set (Fin n → ℝ) := S
        let Z₀ : Set (Fin n → ℝ) := Z
        have hZmeas : NullMeasurableSet Z₀ μ :=
          (MeasurableEmbedding.subtype_coe hE).measurableSet_image.mpr
            (hf (measurableSet_singleton 0))
        have hSZsubE : S ∪ Z ⊆ E := by
          rintro _ (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.property
        have hsum_le : μ S + μ Z ≤ μ E := by
          calc
            μ S + μ Z = μ (S₀ ∪ Z₀) :=
              (measure_union₀ hZmeas hdisj.aedisjoint).symm
            _ ≤ μ E := measure_mono hSZsubE
        have hE_le : μ E ≤ μ Z + μ Z := by
          have h := (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num))
            (Or.inl (by norm_num))).mp hzero
          rwa [mul_two] at h
        exact (ENNReal.add_le_add_iff_right hZne).mp (hsum_le.trans hE_le)
    exact hSZ.trans (measure_mono hZR)

end MeasureTheory
