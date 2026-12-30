/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Upper density of a measurable planar set

For a set $A$ in the Euclidean plane and a point $x$, the upper density of $A$ about $x$ is the
limit superior, as $R \to \infty$, of the fraction $\lambda(A \cap B(x, R)) / \lambda(B(x, R))$
of the disk $B(x, R)$ of radius $R$ about $x$ that $A$ fills, with $\lambda$ the area (Lebesgue
measure).

* `MathlibExt.Geometry.PlanarUpperDensity.upperDensity`: the upper density of a planar set $A$
  about a fixed centre $x$, a value in $[0, 1]$.
* `MathlibExt.Geometry.PlanarUpperDensity.upperDensity_eq`: for every planar set $A$, the upper
  density about $x$ equals the upper density about any other centre $y$.
-/

public section

open MeasureTheory Metric Filter Topology Module
open scoped ENNReal

namespace MathlibExt.Geometry.PlanarUpperDensity

/-- **Upper density of a planar set.** Let $A$ be a subset of the Euclidean plane $\mathbb R^2$ and
$x$ a point of the plane, let $B(x, R)$ be the open disk of radius $R$
about $x$, and let $\lambda$ be the area (Lebesgue measure). The upper density of $A$ about $x$ is

$$\overline\delta(A) = \limsup_{R \to \infty} \frac{\lambda(A \cap B(x, R))}{\lambda(B(x, R))},$$

with the centre $x$ held fixed as the radius grows. The ratio is taken in $[0, \infty]$; for
$R \le 0$ the disk is empty and the ratio is $0 / 0 = 0$, which the limit superior as
$R \to \infty$ does not see. The page takes a Lebesgue-measurable set; the definition makes sense
for every set, the area being Lebesgue outer measure.

Source: as defined on the repository page [Upper density of a measurable planar set](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Geometry/discrete-geometry/part-04/density-of-sets-avoiding-unit-distances/planar-upper-density.md),
which credits [G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, *The density
of planar sets avoiding unit distances* (§1, p. 2, definition preceding (1))][ambrus2022density]
(not read; unverified). -/
noncomputable def upperDensity (A : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  limsup (fun R : ℝ => volume (A ∩ ball x R) / volume (ball x R)) atTop

theorem upperDensity_def (A : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    upperDensity A x =
      limsup (fun R : ℝ => volume (A ∩ ball x R) / volume (ball x R)) atTop := by
  rw [upperDensity]

-- One direction of the centre independence: the upper density about `x` is at most the upper
-- density about `y`.
private theorem upperDensity_le (A : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) : upperDensity A x ≤ upperDensity A y := by
  set d := dist x y with hd
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set u : ℝ → ℝ≥0∞ := fun R => volume (A ∩ ball y R) / volume (ball y R) with hu
  set g : ℝ → ℝ≥0∞ := fun R => volume (ball y (R + d)) / volume (ball x R) with hg
  -- `B(x, R) ⊆ B(y, R + d)`, so `λ(A ∩ B(x, R)) / λ(B(x, R)) ≤ u (R + d) * g R` for `R > 0`
  have hle : ∀ᶠ R in atTop, volume (A ∩ ball x R) / volume (ball x R) ≤
      ((fun R => u (R + d)) * g) R := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hsub : ball x R ⊆ ball y (R + d) := ball_subset_ball' (by rw [hd])
    have hc0 : volume (ball y (R + d)) ≠ 0 := (measure_ball_pos volume _ (by positivity)).ne'
    have hct : volume (ball y (R + d)) ≠ ∞ := measure_ball_lt_top.ne
    simp only [Pi.mul_apply, hu, hg]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← mul_assoc (volume (ball y (R + d)))⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    exact mul_le_mul' (measure_mono (Set.inter_subset_inter_right A hsub)) le_rfl
  -- the ratio of the two areas is `((R + d) / R)² → 1`
  have hg1 : Tendsto g atTop (𝓝 1) := by
    have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal ((1 + d / R) ^ 2)) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2 :
        Tendsto (fun R : ℝ => (1 + d / R) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)))
      simpa using ENNReal.tendsto_ofReal h
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hRd : 0 ≤ R + d := by positivity
    simp only [hg]
    rw [Measure.addHaar_ball volume y hRd, Measure.addHaar_ball volume x hR.le,
      finrank_euclideanSpace_fin, ENNReal.mul_div_mul_right _ _ hV0 hVt,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  -- shifting the radius by `d` does not change the limit superior
  have hshift : limsup (fun R => u (R + d)) atTop = limsup u atTop := by
    change limsup (u ∘ fun R => R + d) atTop = _
    rw [Filter.limsup_comp, map_add_atTop_eq]
  have hglim : limsup g atTop = 1 := hg1.limsup_eq
  rw [upperDensity_def, upperDensity_def]
  calc limsup (fun R : ℝ => volume (A ∩ ball x R) / volume (ball x R)) atTop
      ≤ limsup ((fun R => u (R + d)) * g) atTop := limsup_le_limsup hle
    _ ≤ limsup (fun R => u (R + d)) atTop * limsup g atTop :=
        ENNReal.limsup_mul_le' (Or.inr (by rw [hglim]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hglim]; exact one_ne_zero))
    _ = limsup u atTop := by rw [hshift, hglim, mul_one]

/-- **The upper density does not depend on the centre.** For every subset $A$ of the Euclidean
plane, the upper density
$\limsup_{R \to \infty} \lambda(A \cap B(x, R)) / \lambda(B(x, R))$ of $A$ about a fixed centre
$x$, with $B(x, R)$ the open disk of radius $R$ about $x$ and $\lambda$ the area, has the same
value for every choice of the centre $x$. The page states this for Lebesgue-measurable sets; it
holds for every set, the area being Lebesgue outer measure.

Source: as stated on the repository page [Upper density of a measurable planar set](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Geometry/discrete-geometry/part-04/density-of-sets-avoiding-unit-distances/planar-upper-density.md),
which credits [G. Ambrus, A. Csiszárik, M. Matolcsi, D. Varga and P. Zsámboki, *The density
of planar sets avoiding unit distances* (§1, p. 2, definition preceding (1))][ambrus2022density]
(not read; unverified). -/
theorem upperDensity_eq (A : Set (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)) :
    upperDensity A x = upperDensity A y :=
  -- `B(x, R) ⊆ B(y, R + d)` with `d` the distance of the centres, and the ratio of the areas
  -- `((R + d) / R)²` tends to `1`
  le_antisymm (upperDensity_le A x y) (upperDensity_le A y x)

end MathlibExt.Geometry.PlanarUpperDensity
