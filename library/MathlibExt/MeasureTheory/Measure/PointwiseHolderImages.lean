/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Hausdorff measure under pointwise Hölder estimates

The usual image estimate for a Hölder map still holds if each point only controls distances
from itself on a neighborhood of its own size. We group the centers by radius, and use a
countable measurable partition of small diameter on each group. This retains the original
multiplicative constant and does not require the set or its image to be measurable.
-/

public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

namespace PointwiseHolderImages

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {s : Set X} {f : X → Y} {C r : ℝ≥0} {d : ℝ}

section Separable

variable [SeparableSpace X]

private theorem uniform_radius (hr : 0 < r) (hd : 0 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ → dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    μH[d] (f '' s) ≤ (C : ℝ≥0∞) ^ d * μH[(r : ℝ) * d] s := by
  obtain ⟨A, hm, hb, hdiam, hcov, hdis⟩ := SeparableSpace.exists_measurable_partition_diam_le X hδ
  let μ : Measure X := μH[(r : ℝ) * d]
  have split : (⋃ n, A n ∩ s) = s := by rw [← iUnion_inter, hcov, univ_inter]
  have hp (n : ℕ) : HolderOnWith C r f (A n ∩ s) := by
    intro x hx y hy
    have h := hf x hx.2 y hy.2 ((dist_le_diam_of_mem (hb n) hx.1 hy.1).trans (hdiam n))
    simpa only [edist_dist, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg] using ENNReal.ofReal_le_ofReal h
  have hsum : ∑' n, μ (A n ∩ s) = μ s := by
    have h := measure_iUnion (μ := μ.restrict s) hdis hm
    simpa only [hcov, Measure.restrict_apply_univ, Measure.restrict_apply (hm _)] using h.symm
  calc
    _ = μH[d] (⋃ n, f '' (A n ∩ s)) := by rw [← image_iUnion, split]
    _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' n, (C : ℝ≥0∞) ^ d * μ (A n ∩ s) := tsum_le_tsum fun n =>
      (hp n).hausdorffMeasure_image_le hr hd
    _ = _ := by rw [ENNReal.tsum_mul_left, hsum]

/-- **Hausdorff image bound from centered Hölder estimates.**
Let $s$ be any subset of a separable metric space, $f$ a map into a metric space, $r>0$,
$C\ge0$ and $d\ge0$. At each $x\in s$, assume $d_Y(f(x),f(y))\le C d_X(x,y)^r$ for all
$y\in s$ sufficiently near $x$, with the neighborhood allowed to depend on $x$. Then the
Hausdorff outer measures satisfy $\mathcal H^d(f(s))\le C^d\mathcal H^{rd}(s)$, for the
Hausdorff measures defined using diameters in the respective metrics.

Source: proved here. -/
theorem measure_bound (hr : 0 < r) (hd : 0 ≤ d)
    (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    μH[d] (f '' s) ≤ (C : ℝ≥0∞) ^ d * μH[(r : ℝ) * d] s := by
  let u (n : ℕ) := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) := {x ∈ s | ∀ y ∈ s, dist x y ≤ u n → dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)}
  have hm : Monotone S := by
    intro m n hmn x hx; refine ⟨hx.1, fun y hy h => hx.2 y hy (h.trans ?_)⟩
    apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.succ_le_succ hmn
  have hu : (⋃ n, S n) = s := by
    refine Subset.antisymm (iUnion_subset fun n => (show S n ⊆ s from fun _ h => h.1)) ?_
    intro x hx
    obtain ⟨δ, hδ, hh⟩ := nhdsWithin_basis_ball.eventually_iff.mp (hf x hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨n, hx, fun y hy hxy => hh ⟨?_, hy⟩⟩
    rw [mem_ball, dist_comm]; exact hxy.trans_lt hn
  have him : Monotone (fun n => f '' S n) := fun _ _ h => image_mono (hm h)
  rw [← hu, image_iUnion, him.measure_iUnion]; apply iSup_le; intro n
  refine (uniform_radius (s := S n) (f := f) (C := C) hr hd (δ := u n) (by dsimp [u]; positivity)
    (fun x hx y hy h => hx.2 y hy.1 h)).trans ?_
  gcongr; exact subset_iUnion S n

end Separable

/-- **Point-dependent Hölder constants preserve Hausdorff nullity at the scaled exponent.**
Let $s$ be any subset of a metric space, $f$ a map into a metric space, $r>0$ and
$d\ge0$. At each $x\in s$ suppose there is a finite constant $C_x\ge0$ such that, for $y$
sufficiently near $x$ within $s$, $d_Y(f(x),f(y))\le C_x d_X(x,y)^r$. If $s$ has zero
$rd$-dimensional Hausdorff outer measure, then $f(s)$ has zero $d$-dimensional Hausdorff
outer measure.

Source: proved here. -/
theorem image_null (hr : 0 < r) (hd : 0 ≤ d)
    (hf : ∀ x ∈ s, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝[s] x, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ))
    (hs : μH[(r : ℝ) * d] s = 0) : μH[d] (f '' s) = 0 := by
  let S (n : ℕ) := {x ∈ s | ∀ᶠ y in 𝓝[s] x, dist (f x) (f y) ≤ (n : ℝ) * dist x y ^ (r : ℝ)}
  have hu : (⋃ n, S n) = s := by
    refine Subset.antisymm (iUnion_subset fun n => (show S n ⊆ s from fun _ h => h.1)) ?_
    intro x hx
    obtain ⟨c, hc⟩ := hf x hx
    refine mem_iUnion.mpr ⟨⌈(c : ℝ)⌉₊, hx, ?_⟩
    filter_upwards [hc] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg dist_nonneg _))
  rw [← hu, image_iUnion]; apply measure_iUnion_null; intro n
  have hsub : S n ⊆ s := fun _ h => h.1
  have hnull := measure_mono_null hsub hs
  let : SeparableSpace (S n) :=
    (isSeparable_of_hausdorffMeasure_ne_top (hnull.trans_ne ENNReal.zero_ne_top)).separableSpace
  have e : ((↑) : S n → X) '' univ = S n := by simp
  have hmass := (isometry_subtype_coe (s := S n)).hausdorffMeasure_image
    (Or.inl (mul_nonneg r.coe_nonneg hd)) (univ : Set (S n))
  rw [e, hnull] at hmass
  have h := measure_bound (C := (n : ℝ≥0)) (s := (univ : Set (S n)))
    (f := f ∘ ((↑) : S n → X)) hr hd (fun x _ => by
      rw [nhdsWithin_univ]
      have hxy := x.property.2.filter_mono (nhdsWithin_mono x.val hsub)
      rw [← map_nhds_subtype_val x] at hxy
      simpa only [Filter.eventually_map, NNReal.coe_natCast, Function.comp_apply, Subtype.dist_eq]
        using hxy)
  rw [image_comp, e, ← hmass, mul_zero] at h
  exact le_zero_iff.mp h

/-- **Pointwise Lipschitz maps of Euclidean null sets have null image.**
Let $s\subseteq\mathbb R^n$ have Lebesgue outer measure zero. Suppose $f:\mathbb R^n\to\mathbb R^n$
satisfies $\|f(y)-f(x)\|_\infty\le C_x\|y-x\|_\infty$ for every $x\in s$ and all sufficiently
nearby $y\in s$, for some finite nonnegative $C_x$ depending on $x$. Then $f(s)$ has Lebesgue
outer measure zero. No regularity is required off $s$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise
10.3.6(b), p. 115, asks for the null-image result for a continuously differentiable map on an
open set. The centered estimates on the null set alone are a weaker hypothesis, proved here. -/
theorem volume_image_null {n : ℕ} {A : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : volume A = 0) (hg : ∀ x ∈ A, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝[A] x,
      dist (g x) (g y) ≤ C * dist x y) : volume (g '' A) = 0 := by
  have H := image_null (s := A) (f := g) (r := 1) (d := (Fintype.card (Fin n) : ℝ))
    zero_lt_one (Nat.cast_nonneg _) (by simpa using hg)
    (by simpa only [NNReal.coe_one, one_mul, hausdorffMeasure_pi_real] using hA)
  simpa only [hausdorffMeasure_pi_real] using H

end PointwiseHolderImages
