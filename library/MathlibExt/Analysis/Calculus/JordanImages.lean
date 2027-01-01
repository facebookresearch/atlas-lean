/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Boundaries of continuously differentiable images

At a regular interior point the inverse function theorem gives a neighbourhood in the image.
In equal dimensions the image of the remaining, critical, interior points is null.
-/

public section

open Set Filter MeasureTheory Bornology
open scoped Topology

variable {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} {g : (ι → ℝ) → (ι → ℝ)}

/-- **Boundary points of a compact image.** Let $S$ be a compact subset of a
finite-dimensional real coordinate space, and let $g$ be continuously differentiable on $S$, with
domain and target of the same dimension $n$. Each boundary point of $g(S)$ is the image either of
a point of $\partial S$ or of an interior point of $S$ where $\det Dg=0$.

The source's setting, with $g:U\to\mathbb R^n$ continuously differentiable on an open set
$U\supseteq S$, is a special case: being $C^1$ on $S$ itself suffices.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, proof of
Proposition 10.5.9, pp. 126–127. The source assumes injectivity, Jordan measurability of $S$, and a
nonvanishing determinant on $S$; the containment including critical interior preimages is derived
here from its inverse-function argument. -/
theorem frontier_image_subset_image_frontier_union_critical (hs : IsCompact s)
    (hg : ContDiffOn ℝ 1 g s) :
    frontier (g '' s) ⊆ g '' frontier s ∪ g '' {x ∈ interior s | (fderiv ℝ g x).det = 0} := by
  have hT := hs.image_of_continuousOn hg.continuousOn
  intro y hy
  obtain ⟨x, hxs, rfl⟩ := hT.isClosed.frontier_subset hy
  by_cases hi : x ∈ interior s
  · right
    refine ⟨x, ⟨hi, ?_⟩, rfl⟩
    by_contra hreg
    let e := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hreg
    have hD : HasStrictFDerivAt g (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) x := by
      simpa [e] using
        ((hg x hxs).contDiffAt (mem_interior_iff_mem_nhds.mp hi)).hasStrictFDerivAt_fderiv
          one_ne_zero
    have hmem := Filter.image_mem_map (m := g) (mem_interior_iff_mem_nhds.mp hi)
    rw [hD.map_nhds_eq_of_equiv] at hmem
    exact hy.2 (mem_interior_iff_mem_nhds.mpr hmem)
  · exact Or.inl ⟨x, ⟨subset_closure hxs, hi⟩, rfl⟩

/-- **Boundary of an image regular on the interior.** Let $S$ be compact in a
finite-dimensional real coordinate space, and let $g$ be continuously differentiable on $S$ with
the same domain and target dimension $n$. If $\det Dg(x)\ne0$ at every interior point of $S$,
then $\partial(g(S))\subseteq g(\partial S)$.

The source's setting, with $g:U\to\mathbb R^n$ continuously differentiable on an open set
$U\supseteq S$, is a special case: being $C^1$ on $S$ itself suffices.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, proof of
Proposition 10.5.9, pp. 126–127. The source assumes injectivity, Jordan measurability of $S$, and
regularity on all of $S$; the containment with regularity only on the interior is derived here. -/
theorem frontier_image_subset_image_frontier_of_det_ne_zero (hs : IsCompact s)
    (hg : ContDiffOn ℝ 1 g s) (hreg : ∀ x ∈ interior s, (fderiv ℝ g x).det ≠ 0) :
    frontier (g '' s) ⊆ g '' frontier s := by
  intro y hy
  rcases frontier_image_subset_image_frontier_union_critical hs hg hy with h | ⟨x, hx, _⟩
  · exact h
  · exact (hreg x hx.1 hx.2).elim

/-- **Continuously differentiable images of compact Jordan measurable sets.** Let $S$ be compact
with boundary of Lebesgue measure zero in a finite-dimensional real coordinate space. If $g$ is
continuously differentiable on $S$ with the same domain and target dimension $n$, then $g(S)$ is
bounded and its boundary has Lebesgue measure zero.

The source's setting, with $g:U\to\mathbb R^n$ continuously differentiable on an open set
$U\supseteq S$, is a special case: being $C^1$ on $S$ itself suffices.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.9, pp. 126–127, with the boundary criterion of Proposition 10.5.1, p. 123. The source assumes
$g$ injective on $U$ and $\det Dg$ nonzero on $S$; the statement without these hypotheses is
derived here. -/
theorem isBounded_image_and_volume_frontier_image_eq_zero (hs : IsCompact s)
    (hg : ContDiffOn ℝ 1 g s) (hfr : volume (frontier s) = 0) :
    IsBounded (g '' s) ∧ volume (frontier (g '' s)) = 0 := by
  refine ⟨(hs.image_of_continuousOn hg.continuousOn).isBounded,
    measure_mono_null (frontier_image_subset_image_frontier_union_critical hs hg)
      (measure_union_null ?_ ?_)⟩
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hg.differentiableOn one_ne_zero).mono hs.isClosed.frontier_subset) hfr
  · apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ g)
    · intro x hx
      exact (((hg.differentiableOn one_ne_zero) x (interior_subset hx.1)).differentiableAt
        (mem_interior_iff_mem_nhds.mp hx.1)).hasFDerivAt.hasFDerivWithinAt
    · exact fun x hx => hx.2
