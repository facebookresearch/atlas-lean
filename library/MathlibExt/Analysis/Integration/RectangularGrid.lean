/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Partition.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# A rectangular partition with controlled side lengths

The number of intervals in each coordinate is independent of the others. Taking the ceiling
of the side length divided by the requested mesh gives a grid without a short remainder cell.
-/

public section

open Set BoxIntegral Filter
open scoped Topology

namespace RectangularGrid

variable {ι : Type*}

private lemma index_for {a w x : ℝ} {m : ℕ} (hw : 0 < w) (hx : a < x)
    (hend : x ≤ a + m * w) : ∃ j : Fin m,
      a + (j : ℝ) * w < x ∧ x ≤ a + ((j : ℝ) + 1) * w := by
  let q := (x - a) / w
  have hq : 0 < q := div_pos (sub_pos.mpr hx) hw
  have hceil : ⌈q⌉₊ ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr (by linarith))
  have hpos := Nat.ceil_pos.mpr hq
  let k := ⌈q⌉₊ - 1
  have hk : k + 1 = ⌈q⌉₊ := Nat.sub_add_cancel hpos
  have hk' : k < ⌈q⌉₊ := by omega
  refine ⟨⟨k, by omega⟩, ?_, ?_⟩
  · have H := (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp hk'); dsimp; linarith
  · have H := (div_le_iff₀ hw).mp (Nat.le_ceil q)
    have e : (k : ℝ) + 1 = (⌈q⌉₊ : ℝ) := by exact_mod_cast hk
    change x ≤ a + ((k : ℝ) + 1) * w; rw [e]; linarith

/-- **Cell of an equally spaced rectangular grid.**
In a box with corners $a,b$, choose a subdivision count $m_i$ along each axis and one index
$0\le j_i<m_i$ for each axis. Put $w_i=(b_i-a_i)/m_i$. The cell indexed by $j$ has coordinate
intervals $(a_i+j_iw_i,a_i+(j_i+1)w_i]$; its closed representative includes both endpoints.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, partition
construction after Definition 10.1.1, pp. 91–92. The source forms closed cells using arbitrary
coordinate cuts; the equally spaced cuts and half-open representative are used here. -/
@[expose]
noncomputable def gridCell (I : Box ι) (m : ι → ℕ) (j : ∀ i, Fin (m i)) : Box ι where
  lower i := I.lower i + (j i : ℝ) * ((I.upper i - I.lower i) / m i)
  upper i := I.lower i + ((j i : ℝ) + 1) * ((I.upper i - I.lower i) / m i)
  lower_lt_upper i := by
    have hn : 0 < m i := Nat.zero_lt_of_lt (j i).isLt
    have hw : 0 < (I.upper i - I.lower i) / m i :=
      div_pos (sub_pos.mpr (I.lower_lt_upper i)) (by exact_mod_cast hn)
    linarith

/-- **A rectangular grid with prescribed subdivision counts.**
Let $I$ be a nondegenerate rectangular box in a finite real coordinate space. For any choice
of positive integers $m_i$, there is a finite partition into precisely $\prod_i m_i$ half-open
subboxes whose side in coordinate $i$ always has length $(b_i-a_i)/m_i$, where $a_i,b_i$ are
the lower and upper endpoints of $I$. The cells are precisely the Cartesian products of the
coordinate intervals $(a_i+j_i w_i,a_i+(j_i+1)w_i]$, where $w_i=(b_i-a_i)/m_i$ and $j$ runs
over all index tuples with $0\le j_i<m_i$. Their closures cover the entire closed rectangle.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, after
Definition 10.1.1, pp. 91–92, describes the closed cells of a coordinate partition and their
cover of the rectangle. Exercise 10.7.4 in §10.7, p. 138, asks for control of the side lengths.
The equally spaced grid for prescribed counts, its cell count, and its formulation as a
half-open partition whose closed cells cover the rectangle are derived here. -/
theorem exists_partition_of_counts [Fintype ι] (I : Box ι) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ π : Prepartition I, π.IsPartition ∧ (π.boxes : Set (Box ι)) = range (gridCell I m) ∧
      π.boxes.card = ∏ i, m i ∧
      (∀ J ∈ π, ∀ i, J.upper i - J.lower i = (I.upper i - I.lower i) / m i) ∧
      Box.Icc I ⊆ ⋃ J ∈ π.boxes, Box.Icc J := by
  classical
  let w := fun i => (I.upper i - I.lower i) / m i
  have hw (i) : 0 < w i := div_pos (sub_pos.mpr (I.lower_lt_upper i)) (by exact_mod_cast hm i)
  have end_eq (i) : I.lower i + m i * w i = I.upper i := by
    dsimp [w]; field_simp [Nat.ne_of_gt (hm i)]; ring
  let cell := gridCell I m
  have le_cell (j) : cell j ≤ I := by
    apply Box.le_iff_bounds.mpr
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change I.lower i ≤ I.lower i + (j i : ℝ) * w i
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hw i).le)
    · change I.lower i + ((j i : ℝ) + 1) * w i ≤ I.upper i
      rw [← end_eq i]; apply add_le_add_right; apply mul_le_mul_of_nonneg_right _ (hw i).le
      exact_mod_cast (j i).isLt
  have eq_idx {j k : ∀ i, Fin (m i)} {x : ι → ℝ} (h : x ∈ cell j) (h' : x ∈ cell k) : j = k := by
    funext i
    have H {l l' : ∀ i, Fin (m i)} (hl : x ∈ cell l) (hl' : x ∈ cell l') : l i ≤ l' i := by
      by_contra! hh
      have hle : (l' i : ℝ) + 1 ≤ (l i : ℝ) := by exact_mod_cast hh
      have hh₁ := (hl i).1; have hh₂ := (hl' i).2
      change I.lower i + (l i : ℝ) * w i < x i at hh₁
      change x i ≤ I.lower i + ((l' i : ℝ) + 1) * w i at hh₂
      linarith [mul_le_mul_of_nonneg_right hle (hw i).le]
    exact le_antisymm (H h h') (H h' h)
  have inj : Function.Injective cell := by
    intro j k e
    exact eq_idx (cell j).upper_mem (e ▸ (cell k).upper_mem)
  let π : Prepartition I := {
    boxes := Finset.univ.image cell
    le_of_mem' := by intro J hJ; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hJ; exact le_cell j
    pairwiseDisjoint := by
      intro J hJ J' hJ' hne
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hJ
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hJ'
      exact disjoint_left.mpr (fun _ hx hy => hne (congrArg cell (eq_idx hx hy))) }
  have mem_cells (j) : cell j ∈ π := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    choose j hj using fun i => index_for (m := m i) (hw i) (hx i).1 (by rw [end_eq]; exact (hx i).2)
    exact ⟨cell j, mem_cells j, fun i => hj i⟩
  · ext J
    constructor
    · intro hJ
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (show J ∈ Finset.univ.image cell from hJ)
      exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      exact mem_cells j
  · change (Finset.univ.image cell).card = _
    rw [Finset.card_image_of_injective _ inj]; simp [Fintype.card_pi]
  · intro J hJ i
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hJ
    change I.lower i + ((j i : ℝ) + 1) * w i - (I.lower i + (j i : ℝ) * w i) = w i
    ring
  · intro x hx
    have H (i) : ∃ j : Fin (m i), I.lower i + (j : ℝ) * w i ≤ x i ∧
        x i ≤ I.lower i + ((j : ℝ) + 1) * w i := by
      rcases (hx.1 i).eq_or_lt with hh | hh
      · exact ⟨⟨0, hm i⟩, by simp [hh], by simp [hh, (hw i).le]⟩
      · obtain ⟨j,hj₁,hj₂⟩ := index_for (m := m i) (hw i) hh (by rw [end_eq]; exact hx.2 i)
        exact ⟨j, hj₁.le, hj₂⟩
    choose j hj using H
    exact mem_iUnion₂.mpr ⟨cell j, mem_cells j, ⟨fun i => (hj i).1, fun i => (hj i).2⟩⟩

variable [Finite ι]

/-- **A rectangular partition without short remainder sides.**
If $0<\delta$ is at most every side length of a nondegenerate rectangular box $I$ in a finite
real coordinate space, then $I$ admits a finite grid partition with all subbox side lengths
between $\delta/2$ and $\delta$, inclusive. For some positive counts $m_i$, its cells are exactly
the products of the equally spaced coordinate intervals. The closed cells cover the closed
rectangle; the half-open cells partition the half-open rectangle exactly.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.4, p. 138, with the partition convention of §10.1. The explicit sufficient
threshold and equally spaced cuts for nondegenerate sides, with half-open representatives and
closed-face coverage, are derived here. -/
theorem exists_partition_side_between (I : Box ι) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ i, δ ≤ I.upper i - I.lower i) : ∃ π : Prepartition I, π.IsPartition ∧
      (∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (π.boxes : Set (Box ι)) = range (gridCell I m)) ∧
      (∀ J ∈ π, ∀ i, δ / 2 ≤ J.upper i - J.lower i ∧ J.upper i - J.lower i ≤ δ) ∧
      Box.Icc I ⊆ ⋃ J ∈ π.boxes, Box.Icc J := by
  let := Fintype.ofFinite ι
  let L := fun i => I.upper i - I.lower i
  let m := fun i => ⌈L i / δ⌉₊
  have hm (i) : 0 < m i := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr (I.lower_lt_upper i)) hδ)
  obtain ⟨π, hπ, hgrid, -, hw, hc⟩ := exists_partition_of_counts I m hm
  refine ⟨π, hπ, ⟨m, hm, hgrid⟩, fun J hJ i => ?_, hc⟩
  rw [hw J hJ i]; change δ / 2 ≤ L i / m i ∧ L i / m i ≤ δ
  have H : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hu := (div_le_iff₀ hδ).mp (Nat.le_ceil (L i / δ))
  have hq : 0 ≤ L i / δ := div_nonneg (sub_nonneg.mpr (I.lower_le_upper i)) hδ.le
  have hl := Nat.ceil_lt_add_one hq
  have hh := (lt_div_iff₀ hδ).mp (show (m i : ℝ) - 1 < L i / δ by linarith)
  exact ⟨(le_div_iff₀ H).mpr (by nlinarith [show δ ≤ L i from hle i]),
    (div_le_iff₀ H).mpr (by linarith [mul_comm δ (m i : ℝ)])⟩

private lemma interior_subset_cell (J : Box ι) : interior (Box.Icc J) ⊆ J := by
  rw [Box.Icc_eq_pi, interior_pi_set finite_univ]
  simp only [interior_Icc]
  exact fun _ hx i => Ioo_subset_Ioc_self (hx i (mem_univ i))

/-- **Partition of a closed rectangle at any sufficiently small positive mesh.**
For every nondegenerate closed rectangle in a finite real coordinate space and all sufficiently
small $\delta>0$, there is a grid of closed subrectangles whose union is the given rectangle,
with pairwise disjoint interiors. Its cells are exactly the products formed by dividing side $i$
into $m_i>0$ equal intervals for each $i$. Every side of every cell has length in
$[\delta/2,\delta]$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.7, Exercise 10.7.4, p. 138. The statement here is for rectangles with positive side lengths;
equally spaced subdivisions in each coordinate are derived here. -/
theorem eventually_closed_rectangle_partition (I : Box ι) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ s : Finset (Box ι),
      (∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (s : Set (Box ι)) = range (gridCell I m)) ∧
      (⋃ J ∈ s, Box.Icc J) = Box.Icc I ∧
      (s : Set (Box ι)).Pairwise
        (fun A B => Disjoint (interior (Box.Icc A)) (interior (Box.Icc B))) ∧
      ∀ J ∈ s, ∀ i, δ / 2 ≤ J.upper i - J.lower i ∧ J.upper i - J.lower i ≤ δ := by
  have hside : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < I.upper i - I.lower i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (sub_pos.mpr (I.lower_lt_upper i))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hside] with δ hδ hle
  obtain ⟨π, -, hgrid, hw, hcov⟩ := exists_partition_side_between I hδ (fun i => (hle i).le)
  refine ⟨π.boxes, hgrid, Subset.antisymm ?_ hcov, ?_, hw⟩
  · exact iUnion₂_subset fun J hJ => Box.le_iff_Icc.mp (π.le_of_mem hJ)
  · intro A hA B hB hne
    exact (π.disjoint_coe_of_mem hA hB hne).mono (interior_subset_cell A) (interior_subset_cell B)

end RectangularGrid
