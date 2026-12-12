/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Partition.Measure

/-!
# Darboux sums for finite partitions into boxes

The partition uses disjoint half-open cells. Each cell's height is taken over its closure,
so a boundary value contributes to the extrema of all adjacent cells.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace BoxIntegral.Prepartition

variable {ι : Type*} [Fintype ι] {I : Box ι} {π σ : Prepartition I} {f : (ι → ℝ) → ℝ}

/-- **Lower Darboux sum on boxes.** For a finite coordinate set, let $I=\prod_i(a_i,b_i]$ with
$a_i<b_i$ and let $P$ be any finite family of disjoint half-open subboxes of $I$. For a real
function $f$, the lower sum is $\sum_{J\in P}|J|\inf_{x\in\bar J}f(x)$, where $|J|$ is Lebesgue
volume. A cell unbounded below in function values uses height zero; the empty sum is zero.
Derived here from Lebl, *Basic Analysis II*, v6.3, §10.1.1, pp. 91–92: the source uses bounded
functions and full coordinate-grid partitions of closed rectangles, allowing degenerate sides. -/
noncomputable def lowerDarbouxSum (π : Prepartition I) (f : (ι → ℝ) → ℝ) : ℝ :=
  ∑ J ∈ π.boxes, sInf (f '' Box.Icc J) * volume.real (J : Set (ι → ℝ))

/-- **Upper Darboux sum on boxes.** For a finite coordinate set, let $I=\prod_i(a_i,b_i]$ with
$a_i<b_i$ and let $P$ be any finite family of disjoint half-open subboxes of $I$. For a real
function $f$, the upper sum is $\sum_{J\in P}|J|\sup_{x\in\bar J}f(x)$ with Lebesgue volumes
$|J|$. A cell unbounded above in function values uses height zero; the empty sum is zero.
Derived here from Lebl, *Basic Analysis II*, v6.3, §10.1.1, pp. 91–92: the source uses bounded
functions and full coordinate-grid partitions of closed rectangles, allowing degenerate sides. -/
noncomputable def upperDarbouxSum (π : Prepartition I) (f : (ι → ℝ) → ℝ) : ℝ :=
  ∑ J ∈ π.boxes, sSup (f '' Box.Icc J) * volume.real (J : Set (ι → ℝ))

private theorem volume_eq_sum {J : Box ι} {τ : Prepartition J} (hτ : τ.IsPartition) :
    volume.real (J : Set (ι → ℝ)) = ∑ K ∈ τ.boxes, volume.real (K : Set (ι → ℝ)) := by
  rw [← τ.measure_iUnion_toReal, hτ.iUnion_eq]

omit [Fintype ι] in
private theorem image_nonempty (f : (ι → ℝ) → ℝ) (J : Box ι) : (f '' Box.Icc J).Nonempty :=
  ⟨_, mem_image_of_mem f J.lower_mem_Icc⟩

/-- **Bounds on the sums for one box partition.** Let $I=\prod_i(a_i,b_i]$, with finitely many
coordinates and $a_i<b_i$ for each. Let $P$ partition $I$ into finitely many disjoint half-open
boxes. Suppose $m\le f(x)\le M$ on the closure of $I$. For $L(P,f)$ and $U(P,f)$ formed by
weighting the infimum and supremum on each closed cell by its Lebesgue volume,
$m|I|\le L(P,f)\le U(P,f)\le M|I|$. Derived here from Lebl, *Basic Analysis II*, v6.3,
§10.1.1, Proposition 10.1.2, p. 92, for grid partitions of possibly degenerate closed rectangles. -/
theorem darbouxSum_bounds (hπ : π.IsPartition) {m M : ℝ}
    (hf : ∀ x ∈ Box.Icc I, m ≤ f x ∧ f x ≤ M) :
    m * volume.real (I : Set (ι → ℝ)) ≤ π.lowerDarbouxSum f ∧
    π.lowerDarbouxSum f ≤ π.upperDarbouxSum f ∧
    π.upperDarbouxSum f ≤ M * volume.real (I : Set (ι → ℝ)) := by
  have hmem {J : Box ι} (hJ : J ∈ π) {v : ℝ} (hv : v ∈ f '' Box.Icc J) : m ≤ v ∧ v ≤ M := by
    obtain ⟨x, hx, rfl⟩ := hv
    exact hf x (Box.le_iff_Icc.mp (π.le_of_mem hJ) hx)
  rw [volume_eq_sum hπ, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum (fun J hJ => ?_), Finset.sum_le_sum (fun J hJ => ?_),
    Finset.sum_le_sum (fun J hJ => ?_)⟩
  · exact mul_le_mul_of_nonneg_right (le_csInf (image_nonempty f J) fun _ hv => (hmem hJ hv).1)
      ENNReal.toReal_nonneg
  · exact mul_le_mul_of_nonneg_right (csInf_le_csSup (image_nonempty f J)
      ⟨m, fun _ hv => (hmem hJ hv).1⟩ ⟨M, fun _ hv => (hmem hJ hv).2⟩) ENNReal.toReal_nonneg
  · exact mul_le_mul_of_nonneg_right (csSup_le (image_nonempty f J) fun _ hv => (hmem hJ hv).2)
      ENNReal.toReal_nonneg

omit [Fintype ι] in
private theorem sum_over_refinement (hle : σ ≤ π) (g : Box ι → ℝ) :
    ∑ K ∈ σ.boxes, g K = ∑ J ∈ π.boxes, ∑ K ∈ (σ.restrict J).boxes, g K := by
  classical
  calc
    _ = ∑ K ∈ (π ⊓ σ).boxes, g K := by rw [inf_eq_right.mpr hle]
    _ = _ := π.sum_biUnion_boxes _ _

/-- **Darboux bounds tighten under subdivision.** Let $I=\prod_i(a_i,b_i]$ have finitely many
coordinates and $a_i<b_i$. Suppose $f$ is bounded above and below on its closure. Let $Q$ be a
finite partition of $I$ by disjoint half-open boxes, and let $P$ be a finite family of disjoint
subboxes such that each cell of $Q$ is contained in a cell of $P$. Then $L(P,f)\le L(Q,f)$ and
$U(Q,f)\le U(P,f)$, with the lower and upper sums using the infima and suprema on the closed
cells and their Lebesgue volumes. Derived here from Lebl, *Basic Analysis II*, v6.3, §10.1.2,
Proposition 10.1.5, pp. 93–94, which uses coordinate-grid refinements of possibly degenerate
closed rectangles. -/
theorem darbouxSum_refinement (hσ : σ.IsPartition) (hle : σ ≤ π)
    (hb : BddBelow (f '' Box.Icc I)) (hB : BddAbove (f '' Box.Icc I)) :
    π.lowerDarbouxSum f ≤ σ.lowerDarbouxSum f ∧ σ.upperDarbouxSum f ≤ π.upperDarbouxSum f := by
  unfold lowerDarbouxSum upperDarbouxSum
  rw [sum_over_refinement hle (fun K => sInf (f '' Box.Icc K) * volume.real (K : Set (ι → ℝ))),
    sum_over_refinement hle (fun K => sSup (f '' Box.Icc K) * volume.real (K : Set (ι → ℝ)))]
  constructor <;> apply Finset.sum_le_sum <;> intro J hJ
  · rw [volume_eq_sum (hσ.restrict (π.le_of_mem hJ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K hK
    exact mul_le_mul_of_nonneg_right (csInf_le_csInf
      (hb.mono (image_mono (Box.le_iff_Icc.mp (π.le_of_mem hJ)))) (image_nonempty f K)
      (image_mono (Box.le_iff_Icc.mp ((σ.restrict J).le_of_mem hK)))) ENNReal.toReal_nonneg
  · rw [volume_eq_sum (hσ.restrict (π.le_of_mem hJ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K hK
    exact mul_le_mul_of_nonneg_right (csSup_le_csSup
      (hB.mono (image_mono (Box.le_iff_Icc.mp (π.le_of_mem hJ)))) (image_nonempty f K)
      (image_mono (Box.le_iff_Icc.mp ((σ.restrict J).le_of_mem hK)))) ENNReal.toReal_nonneg

/-- **Comparison across different box partitions.** Suppose $I=\prod_i(a_i,b_i]$ has finitely
many coordinates and $a_i<b_i$. For a real function $f$ bounded above and below on $\bar I$,
the lower Darboux sum on any finite box partition $P$ is at most the upper Darboux sum on any
other such partition $Q$. Cells partition the half-open box disjointly; their heights are the
infima for $P$ and suprema for $Q$ on the closed cells, with Lebesgue volume weights. Derived here
from the common-refinement comparison in Lebl, *Basic Analysis II*, v6.3, §10.1.2, proof of
Proposition 10.1.6, pp. 94–95, for grid partitions of possibly degenerate closed rectangles. -/
theorem lowerDarbouxSum_le_upperDarbouxSum (hπ : π.IsPartition) (hσ : σ.IsPartition)
    (hb : BddBelow (f '' Box.Icc I)) (hB : BddAbove (f '' Box.Icc I)) :
    π.lowerDarbouxSum f ≤ σ.upperDarbouxSum f := by
  have h := hπ.inf hσ
  obtain ⟨m, hm⟩ := hb
  obtain ⟨M, hM⟩ := hB
  exact (darbouxSum_refinement h inf_le_left ⟨m, hm⟩ ⟨M, hM⟩).1.trans
    ((darbouxSum_bounds h (fun x hx =>
      ⟨hm (mem_image_of_mem _ hx), hM (mem_image_of_mem _ hx)⟩)).2.1.trans
      (darbouxSum_refinement h inf_le_right ⟨m, hm⟩ ⟨M, hM⟩).2)

end BoxIntegral.Prepartition

namespace BoxIntegral.Box

open Prepartition

variable {ι : Type*} [Fintype ι] {I : Box ι} {f : (ι → ℝ) → ℝ}

/-- **Lower Darboux integral of a box.** For $I=\prod_i(a_i,b_i]$, with finitely many coordinates
and $a_i<b_i$, and a real function $f$, take the supremum over all finite partitions $P$ of $I$
into disjoint half-open boxes of $\sum_{J\in P}|J|\inf_{x\in\bar J}f(x)$, using Lebesgue volumes.
An unbounded-below cell has height zero; an unbounded-above collection of sums has supremum zero
by convention. Derived here from Lebl, *Basic Analysis II*, v6.3, §10.1.2, Definition 10.1.3,
p. 93, for bounded functions on coordinate grids of possibly degenerate closed rectangles. -/
noncomputable def lowerDarbouxIntegral (I : Box ι) (f : (ι → ℝ) → ℝ) : ℝ :=
  ⨆ P : {π : Prepartition I // π.IsPartition}, P.1.lowerDarbouxSum f

/-- **Upper Darboux integral of a box.** For $I=\prod_i(a_i,b_i]$, with finitely many coordinates
and $a_i<b_i$, and a real function $f$, take the infimum over all finite partitions $P$ of $I$
into disjoint half-open boxes of $\sum_{J\in P}|J|\sup_{x\in\bar J}f(x)$, using Lebesgue volumes.
An unbounded-above cell has height zero; an unbounded-below collection of sums has infimum zero
by convention. Derived here from Lebl, *Basic Analysis II*, v6.3, §10.1.2, Definition 10.1.3,
p. 93, for bounded functions on coordinate grids of possibly degenerate closed rectangles. -/
noncomputable def upperDarbouxIntegral (I : Box ι) (f : (ι → ℝ) → ℝ) : ℝ :=
  ⨅ P : {π : Prepartition I // π.IsPartition}, P.1.upperDarbouxSum f

private theorem range_bounds (hb : BddBelow (f '' Box.Icc I)) (hB : BddAbove (f '' Box.Icc I)) :
    BddAbove (range fun P : {π : Prepartition I // π.IsPartition} => P.1.lowerDarbouxSum f) ∧
    BddBelow (range fun P : {π : Prepartition I // π.IsPartition} => P.1.upperDarbouxSum f) := by
  have ht := isPartitionTop I
  constructor
  · refine ⟨(⊤ : Prepartition I).upperDarbouxSum f, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact lowerDarbouxSum_le_upperDarbouxSum P.2 ht hb hB
  · refine ⟨(⊤ : Prepartition I).lowerDarbouxSum f, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact lowerDarbouxSum_le_upperDarbouxSum ht P.2 hb hB

/-- **Bounds on the lower and upper box integrals.** Let $I=\prod_i(a_i,b_i]$ have finitely many
coordinates, with $a_i<b_i$. Suppose $m\le f\le M$ on $\bar I$. Write $L_*$ for the supremum
of lower sums and $U^*$ for the infimum of upper sums over all finite partitions of $I$ into
disjoint half-open boxes, using the extrema bounds on the closed cells and Lebesgue volume
weights. Then $m|I|\le L_*\le U^*\le M|I|$. Derived here from Lebl, *Basic Analysis II*, v6.3,
§10.1.2, Proposition 10.1.6, pp. 94–95, for grids of possibly degenerate closed rectangles. -/
theorem darbouxIntegral_bounds {m M : ℝ} (hf : ∀ x ∈ Box.Icc I, m ≤ f x ∧ f x ≤ M) :
    m * volume.real (I : Set (ι → ℝ)) ≤ I.lowerDarbouxIntegral f ∧
    I.lowerDarbouxIntegral f ≤ I.upperDarbouxIntegral f ∧
    I.upperDarbouxIntegral f ≤ M * volume.real (I : Set (ι → ℝ)) := by
  let P : {π : Prepartition I // π.IsPartition} := ⟨⊤, isPartitionTop I⟩
  let := Nonempty.intro P
  have hb : BddBelow (f '' Box.Icc I) := ⟨m, by rintro _ ⟨x, hx, rfl⟩; exact (hf x hx).1⟩
  have hB : BddAbove (f '' Box.Icc I) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hf x hx).2⟩
  obtain ⟨hl, hu⟩ := range_bounds hb hB
  have ht := darbouxSum_bounds P.2 hf
  exact ⟨ht.1.trans (le_ciSup hl P), ciSup_le fun Q => le_ciInf fun R =>
    lowerDarbouxSum_le_upperDarbouxSum Q.2 R.2 hb hB, (ciInf_le hu P).trans ht.2.2⟩

/-- **Small-gap criterion for box Darboux integrals.** Let $I=\prod_i(a_i,b_i]$, with finitely
many coordinates and $a_i<b_i$, and let $f$ be real-valued and bounded above and below on
$\bar I$. The supremum of the lower sums equals the infimum of the upper sums if and only if,
for every $\varepsilon>0$, some finite partition of $I$ into disjoint half-open boxes has upper
sum minus lower sum less than $\varepsilon$. Each sum uses the supremum or infimum on the closed
cells with Lebesgue volume weights. Derived here from Lebl, *Basic Analysis II*, v6.3, §10.1.3,
Proposition 10.1.12, p. 96, for coordinate grids of possibly degenerate closed rectangles. -/
theorem darbouxIntegral_eq_iff (hb : BddBelow (f '' Box.Icc I)) (hB : BddAbove (f '' Box.Icc I)) :
    I.lowerDarbouxIntegral f = I.upperDarbouxIntegral f ↔ ∀ ε > 0, ∃ π : Prepartition I,
      π.IsPartition ∧ π.upperDarbouxSum f - π.lowerDarbouxSum f < ε := by
  let P := {π : Prepartition I // π.IsPartition}
  let : Nonempty P := ⟨⟨⊤, isPartitionTop I⟩⟩
  constructor
  · intro heq ε hε
    have h₁ : I.lowerDarbouxIntegral f - ε / 2 < I.lowerDarbouxIntegral f := by linarith
    have h₂ : I.upperDarbouxIntegral f < I.upperDarbouxIntegral f + ε / 2 := by linarith
    obtain ⟨⟨π, hπ⟩, hπ'⟩ := exists_lt_of_lt_ciSup h₁
    obtain ⟨⟨σ, hσ⟩, hσ'⟩ := exists_lt_of_ciInf_lt h₂
    have h := hπ.inf hσ
    refine ⟨π ⊓ σ, h, ?_⟩
    have hl := (darbouxSum_refinement h inf_le_left hb hB).1
    have hu := (darbouxSum_refinement h inf_le_right hb hB).2
    change I.lowerDarbouxIntegral f - ε / 2 < π.lowerDarbouxSum f at hπ'
    change σ.upperDarbouxSum f < I.upperDarbouxIntegral f + ε / 2 at hσ'
    linarith
  · intro hgap
    obtain ⟨hl, hu⟩ := range_bounds hb hB
    refine le_antisymm (ciSup_le fun Q => le_ciInf fun R =>
      lowerDarbouxSum_le_upperDarbouxSum Q.2 R.2 hb hB) ?_
    by_contra! hlt
    obtain ⟨π, hπ, hπ'⟩ := hgap _ (sub_pos.mpr hlt)
    have hl' : π.lowerDarbouxSum f ≤ I.lowerDarbouxIntegral f := le_ciSup hl ⟨π, hπ⟩
    have hu' : I.upperDarbouxIntegral f ≤ π.upperDarbouxSum f := ciInf_le hu ⟨π, hπ⟩
    linarith

end BoxIntegral.Box
