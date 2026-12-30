/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Basic
public import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.Real.Cardinality
import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion

/-!
# Riemann integrals from tags in a prescribed set

If two Riemann-integrable functions agree somewhere in each subbox, their integrals agree.
In particular, a Riemann-integrable function on a rectangle whose horizontal sections vanish
except at countably many points has integral zero.
-/

public section

open BoxIntegral Set Metric
open scoped NNReal

namespace RiemannDenseTags

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Box ι}

/-- **Arbitrarily fine partitions with tags in a prescribed set.**
Let $I$ be a finite-dimensional rectangular box with nondegenerate sides. Suppose $S$ meets
every closed subbox of $I$ with nondegenerate sides. For every $\delta>0$ there is a partition
of $I$ whose closed cells have diameter at most $\delta$ in the maximum norm and whose tag
in each cell belongs both to that closed cell and to $S$.

Source: [Jiří Lebl, *Basic Analysis II* (§10.2, Exercise 10.2.4, p. 107)][lebl2026basic2]
poses the finite-horizontal-section integral problem. The tag-selection result for an arbitrary
set meeting each subbox is derived here. -/
theorem exists_fine_partition_with_tags {S : Set (ι → ℝ)}
    (hS : ∀ J : Box ι, J ≤ I → (Box.Icc J ∩ S).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : TaggedPrepartition I, π.IsPartition ∧ ∀ J ∈ π,
      π.tag J ∈ Box.Icc J ∩ S ∧ diam (Box.Icc J) ≤ δ := by
  classical
  obtain ⟨π, hm, hp⟩ := IntegrationParams.Riemann.exists_memBaseSet_isPartition I le_rfl
    (fun _ => ⟨δ / 2, half_pos hδ⟩)
  let tag (J : Box ι) := if h : J ∈ π then (hS J (π.toPrepartition.le_of_mem h)).choose else I.lower
  have ht (J : Box ι) (hJ : J ∈ π) : tag J ∈ Box.Icc J ∩ S := by
    simpa [tag, hJ] using (hS J (π.toPrepartition.le_of_mem hJ)).choose_spec
  let τ := BoxIntegral.withTags π.toPrepartition tag (fun J hJ ↦ (ht J hJ).1)
  refine ⟨τ, hp, fun J hJ ↦ ⟨?_, ?_⟩⟩
  · rw [show τ.tag J = tag J from BoxIntegral.withTags_tag hJ]
    exact ht J hJ
  · have h := hm.isSubordinate.diam_le (J := J) hJ
    change diam (Box.Icc J) ≤ 2 * (δ / 2) at h
    linarith

/-- **Agreement at a tag in every subbox determines the Riemann integral.**
Let $f,g$ on the same closed box have tagged Riemann integral values $y,z$ with the same
box-additive weights. The functions take values in a real normed space, and each weight is a
continuous linear map to a real normed space. If every nondegenerate closed subbox contains
a point where $f=g$, then $y=z$. Existence of both integrals is assumed.

Source: [Jiří Lebl, *Basic Analysis II* (§10.2, Exercise 10.2.4, p. 107)][lebl2026basic2] asks
for vanishing on a planar rectangle under a finite-section hypothesis. The agreement criterion
with general box-additive weights is derived here. -/
theorem integral_values_eq_of_subbox_agreement {f g : (ι → ℝ) → E} {y z : F}
    {vol : BoxAdditiveMap ι (E →L[ℝ] F) ⊤}
    (hf : HasIntegral I IntegrationParams.Riemann f vol y)
    (hg : HasIntegral I IntegrationParams.Riemann g vol z)
    (he : ∀ J : Box ι, J ≤ I → ∃ x ∈ Box.Icc J, f x = g x) : y = z := by
  by_contra hn
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨r, hr, H⟩ := hasIntegral_iff.mp (hf.sub hg) (‖y - z‖ / 2) (half_pos hpos)
  let c := I.distortion
  obtain ⟨π, hp, ht⟩ := exists_fine_partition_with_tags (I := I) (S := {x | f x = g x})
    he (r c 0).property
  have hm : IntegrationParams.Riemann.MemBaseSet I c (r c) π := by
    refine ⟨?_, fun _ J hJ => (ht J hJ).1.1, by simp [IntegrationParams.Riemann],
      by simp [IntegrationParams.Riemann]⟩
    intro J hJ x hx
    rw [mem_closedBall, hr c rfl (π.tag J)]
    exact (dist_le_diam_of_mem J.isCompact_Icc.isBounded hx (ht J hJ).1.1).trans (ht J hJ).2
  have hs : integralSum (f - g) vol π = 0 := by
    apply Finset.sum_eq_zero; intro J hJ
    simp only [Pi.sub_apply, show f (π.tag J) = g (π.tag J) from (ht J hJ).1.2, sub_self, map_zero]
  have hh := H c π hm hp
  rw [hs, dist_zero_left] at hh
  linarith

/-- **Zero integral for a function nonzero at countably many points of each horizontal slice.**
On a closed rectangle, suppose that for each height the set of abscissas where $f$ is nonzero
is countable. If $f$ is Riemann integrable, its integral is zero. Here a rectangle with a
zero-length side has value zero; the same convention is used if a lower endpoint exceeds its
upper endpoint. On nondegenerate rectangles the integral uses tags in the closed cells and
weights equal to their areas.

Source: Posed as an exercise in [Jiří Lebl, *Basic Analysis II* (§10.2, Exercise 10.2.4,
p. 107)][lebl2026basic2], for finite horizontal sections, with rectangles as in [Jiří Lebl,
*Basic Analysis II* (Definition 10.1.1, p. 91)][lebl2026basic2]. The countable extension, the
tagged-sum proof and the convention for reversed endpoints are derived here. -/
theorem integral_zero_of_countable_sections (l u : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (hs : ∀ y ∈ Icc (l 1) (u 1), {x ∈ Icc (l 0) (u 0) | f ![x, y] ≠ 0}.Countable)
    (hf : ∀ h : ∀ i, l i < u i, Integrable (Box.mk l u h) IntegrationParams.Riemann f
      BoxAdditiveMap.volume) :
    (if h : ∀ i, l i < u i then integral (Box.mk l u h) IntegrationParams.Riemann f
      BoxAdditiveMap.volume else 0) = 0 := by
  split_ifs with h
  · apply integral_values_eq_of_subbox_agreement (hf h).hasIntegral hasIntegral_zero
    intro J hJ
    obtain ⟨hlo, hhi⟩ := Box.le_iff_bounds.mp hJ
    let y := J.lower 1
    have hy : y ∈ Icc (l 1) (u 1) := ⟨hlo 1, (J.lower_lt_upper 1).le.trans (hhi 1)⟩
    have hnot : ¬Ioo (J.lower 0) (J.upper 0) ⊆ {x ∈ Icc (l 0) (u 0) | f ![x, y] ≠ 0} := by
      intro hh
      exact (J.lower_lt_upper 0).not_ge (Cardinal.Real.Ioo_countable_iff.mp ((hs y hy).mono hh))
    obtain ⟨x, hx, hzero⟩ := not_subset.mp hnot
    have hxI : x ∈ Icc (l 0) (u 0) := ⟨(hlo 0).trans hx.1.le, hx.2.le.trans (hhi 0)⟩
    refine ⟨![x, y], ⟨?_, ?_⟩, by_contra fun hn => hzero ⟨hxI, hn⟩⟩
    · intro i; fin_cases i
      · exact hx.1.le
      · exact le_rfl
    · intro i; fin_cases i
      · exact hx.2.le
      · exact (J.lower_lt_upper 1).le
  · rfl

end RiemannDenseTags
