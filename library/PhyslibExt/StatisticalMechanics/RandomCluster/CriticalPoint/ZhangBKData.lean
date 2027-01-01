/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TwoDimensional.ZhangRotSymmetry
public import MathlibExt.Probability.Percolation.BurtonKeane
public import MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification
public import PhyslibExt.StatisticalMechanics.RandomCluster.BurtonKeaneZeroOrOne
public import PhyslibExt.CondensedMatter.IsingModel.InfiniteVolume
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.Probability.Percolation.Universality.BXPAllAspect
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.DartDef

/-!
# Geometric data for Zhang's argument

Events and limits used in Zhang's proof that there is no infinite cluster at `p = 1/2`: boxes
hitting the infinite cluster, connections inside boxes, side events and the two-scale merge.

## i. Overview

Assuming an infinite cluster exists at `p = 1/2`, it is unique (Burton–Keane:
`zbd_atLeastTwo_halfMeasure_zero`), and the box of radius `n` hits it with probability tending to
`1`. By the square-root trick each side of the box is connected to infinity with probability close
to `1`. The two-scale merge/error events show that two such arms merge inside a larger box except on
a vanishing error event. All results are unconditional; the existence of an infinite cluster enters
only as a hypothesis of later lemmas.

## ii. Key results

- `zbd_boxHitsInfinite_tendsto_one`: the box hits the infinite cluster with probability `→ 1`.
- `zbd_twoScaleError_tendsto_zero`: the two-scale merge error vanishes.
- `zbd_centeredMerge_subset_horizontalCrossing`: merged side arms give a horizontal crossing.

## iii. Table of contents

- A. Boxes hitting the infinite cluster
- B. Connections within boxes
- C. Two-scale merge
- D. Centered sides and rotations

## iv. References

* Y. Zhang's argument, as presented in G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Section
  11.3; and H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes (2018).
* R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech.TwoDim

open StatMech.Lattice StatMech.Universality StatMech.Percolation

lemma zbd_atLeastTwo_halfMeasure_zero :
    halfMeasure (atLeastTwoInfinite 2) = 0 := by
  have hae := MathlibExt.Probability.Percolation.BurtonKeaneWanted.burton_keane_bernoulli 2
    (2⁻¹ : ℝ≥0) half_le_one
  rw [ae_iff] at hae
  have hset : {ω : ConfigSpace (Sym2 (Site 2)) | ¬ numInfiniteClusters 2 ω ≤ 1} =
      atLeastTwoInfinite 2 := by
    rw [← compl_compl (atLeastTwoInfinite 2), atLeastTwoInfinite_compl]
    rfl
  rw [hset] at hae
  simpa [halfMeasure] using hae

/-! ## A. Boxes hitting the infinite cluster -/

/-- The event that some site of `S` is in an infinite cluster. -/
def zbd_sideHasInfinite {d : ℕ} (S : Set (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {omega | ∃ x ∈ S, (cluster d omega x).Infinite}

lemma zbd_sideHasInfinite_measurableSet {d : ℕ} (S : Set (Site d)) :
    MeasurableSet (zbd_sideHasInfinite S) := by
  have heq : zbd_sideHasInfinite S =
      ⋃ x : Site d, ⋃ (_hx : x ∈ S), {omega | (cluster d omega x).Infinite} := by
    ext omega
    simp [zbd_sideHasInfinite]
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable S) fun x _ => measurableSet_clusterInfinite x

lemma zbd_sideHasInfinite_isIncreasing {d : ℕ} (S : Set (Site d)) :
    IsIncreasing (zbd_sideHasInfinite S) := by
  intro omega omega' hle
  rintro ⟨x, hxS, hxinf⟩
  exact ⟨x, hxS, hxinf.mono (cluster_mono hle x)⟩

/-- The event that some site of the box of radius `n` is in an infinite cluster. -/
def zbd_boxHitsInfinite (n : ℕ) : Set (ConfigSpace (Sym2 (Site 2))) :=
  {ω | ∃ x : Site 2, x ∈ box 2 n ∧ (cluster 2 ω x).Infinite}

lemma zbd_boxHitsInfinite_measurableSet (n : ℕ) :
    MeasurableSet (zbd_boxHitsInfinite n) :=
  zbd_sideHasInfinite_measurableSet (box 2 n)

lemma zbd_boxHitsInfinite_mono : Monotone zbd_boxHitsInfinite := by
  rintro n m hnm ω ⟨x, hx, hinf⟩
  exact ⟨x, box_mono 2 hnm hx, hinf⟩

lemma zbd_iUnion_boxHitsInfinite :
    (⋃ n, zbd_boxHitsInfinite n) =
      {ω : ConfigSpace (Sym2 (Site 2)) | ∃ x : Site 2, (cluster 2 ω x).Infinite} := by
  ext ω
  simp only [Set.mem_iUnion, zbd_boxHitsInfinite, Set.mem_ofPred_eq]
  rw [exists_comm]
  simp only [exists_and_right, ← Set.mem_iUnion, iUnion_box, Set.mem_univ, true_and]

lemma zbd_existsInfinite_halfMeasure_one
    (hpos : 0 < halfMeasure.real (Universality.percolationEvent 2)) :
    halfMeasure {ω : ConfigSpace (Sym2 (Site 2)) | ∃ x : Site 2,
      (cluster 2 ω x).Infinite} = 1 := by
  have hbk : bernoulliProductMeasure (E := Sym2 (Site 2)) (2⁻¹ : ℝ≥0) half_le_one
        {omega | numInfiniteClusters 2 omega = 0} = 1 ∨
      bernoulliProductMeasure (E := Sym2 (Site 2)) (2⁻¹ : ℝ≥0) half_le_one
        {omega | numInfiniteClusters 2 omega = 1} = 1 :=
    numInfiniteClusters_zero_or_one _
      (MathlibExt.Probability.Percolation.BurtonKeaneWanted.bernoulli_lattice_ergodic
        (by norm_num) (2⁻¹ : ℝ≥0) half_le_one)
      zbd_atLeastTwo_halfMeasure_zero
  rcases hbk with hzero | hone
  · have hsub : Universality.percolationEvent 2 ⊆
        {ω : ConfigSpace (Sym2 (Site 2)) | numInfiniteClusters 2 ω = 0}ᶜ := by
      intro ω hω hcount
      have hmem : cluster 2 ω 0 ∈ infiniteClusters 2 ω := ⟨hω, 0, rfl⟩
      have hempty : infiniteClusters 2 ω = ∅ := by
        apply (Set.encard_eq_zero.mp ?_)
        simpa [numInfiniteClusters] using hcount
      simp [hempty] at hmem
    have hnull : halfMeasure (Universality.percolationEvent 2) = 0 := by
      apply measure_mono_null hsub
      exact (prob_compl_eq_zero_iff (measurable_numInfiniteClusters
        (MeasurableSet.singleton 0))).2 hzero
    simp [Measure.real, hnull] at hpos
  · have hsub : {ω : ConfigSpace (Sym2 (Site 2)) | numInfiniteClusters 2 ω = 1} ⊆
        {ω : ConfigSpace (Sym2 (Site 2)) | ∃ x : Site 2, (cluster 2 ω x).Infinite} := by
      intro ω hcount
      have hne : infiniteClusters 2 ω ≠ ∅ := by
        intro hempty
        have : numInfiniteClusters 2 ω = 0 := by simp [numInfiniteClusters, hempty]
        rw [hcount] at this
        norm_num at this
      obtain ⟨C, hC⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact ⟨hC.2.choose, hC.2.choose_spec ▸ hC.1⟩
    exact le_antisymm prob_le_one (hone ▸ measure_mono hsub)

lemma zbd_boxHitsInfinite_tendsto_one
    (hpos : 0 < halfMeasure.real (Universality.percolationEvent 2)) :
    Tendsto (fun n => halfMeasure.real (zbd_boxHitsInfinite n)) atTop (nhds 1) := by
  have hmeasure := tendsto_measure_iUnion_atTop (μ := halfMeasure) zbd_boxHitsInfinite_mono
  rw [zbd_iUnion_boxHitsInfinite, zbd_existsInfinite_halfMeasure_one hpos] at hmeasure
  exact (ENNReal.tendsto_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).comp hmeasure

lemma zbd_boxHit_rotated_union_tendsto
    (hpos : 0 < halfMeasure.real (Universality.percolationEvent 2)) :
    Tendsto (fun n =>
      halfMeasure.real (zrs_sideFamily (zbd_boxHitsInfinite n) 0
        ∪ zrs_sideFamily (zbd_boxHitsInfinite n) 1
        ∪ zrs_sideFamily (zbd_boxHitsInfinite n) 2
        ∪ zrs_sideFamily (zbd_boxHitsInfinite n) 3)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (zbd_boxHitsInfinite_tendsto_one hpos)
    tendsto_const_nhds (fun n => ?_) fun _ => measureReal_le_one
  exact measureReal_mono fun _ hω => Or.inl (Or.inl (Or.inl hω))

lemma zbd_connectedWithin_box_of_connected {d : ℕ}
    (omega : ConfigSpace (Sym2 (Site d))) {x y : Site d}
    (hxy : Connected d omega x y) :
    ∃ n, ∃ (hx : x ∈ box d n) (hy : y ∈ box d n),
      ConnectedWithin d omega (box d n) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rcases hxy with ⟨w⟩
  obtain ⟨n, hn⟩ := StatMech.Lattice.finite_subset_box
    ({z : Site d | z ∈ w.support}) w.support.finite_toSet
  have hx : x ∈ box d n := hn w.start_mem_support
  have hy : y ∈ box d n := hn w.end_mem_support
  exact ⟨n, hx, hy, ⟨w.induce (box d n) hn⟩⟩

/-! ## B. Connections within boxes -/

/-- The event that `x` and `y` are joined by an open path inside the box of radius `n`. -/
def zbd_connectedWithinBox {d : ℕ} (x y : Site d) (n : ℕ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {omega | ∃ (hx : x ∈ box d n) (hy : y ∈ box d n),
    ConnectedWithin d omega (box d n) ⟨x, hx⟩ ⟨y, hy⟩}

lemma zbd_connectedWithinBox_subset_connected {d : ℕ} (x y : Site d) (n : ℕ) :
    zbd_connectedWithinBox x y n ⊆ {omega | Connected d omega x y} := by
  rintro omega ⟨_hx, _hy, hxy⟩
  exact hxy.connected

lemma zbd_iUnion_connectedWithinBox {d : ℕ} (x y : Site d) :
    (⋃ n, zbd_connectedWithinBox x y n) = {omega | Connected d omega x y} := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n => zbd_connectedWithinBox_subset_connected x y n
  · intro omega hxy
    obtain ⟨n, hx, hy, hwithin⟩ := zbd_connectedWithin_box_of_connected omega hxy
    exact Set.mem_iUnion.mpr ⟨n, hx, hy, hwithin⟩

lemma zbd_connectedWithinBox_measurableSet {d : ℕ} (x y : Site d) (n : ℕ) :
    MeasurableSet (zbd_connectedWithinBox x y n) := by
  simp only [zbd_connectedWithinBox, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun hx => MeasurableSet.iUnion fun hy =>
    StatMech.RSW.Box.measurableSet_connectedWithin (box d n) ⟨x, hx⟩ ⟨y, hy⟩

/-! ## C. Two-scale merge -/

/-- The event that some site `x ∈ L` and some site `y ∈ R`, each in an infinite open cluster, are
  joined by an open path inside the box of radius `n` (in particular both lie in that box). -/
def zbd_twoScaleMerge {d : ℕ} (L R : Set (Site d)) (n : ℕ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {omega | ∃ x ∈ L, ∃ y ∈ R,
    (cluster d omega x).Infinite ∧ (cluster d omega y).Infinite ∧
      omega ∈ zbd_connectedWithinBox x y n}

/-- The event that some site of `L` and some site of `R` are in infinite open clusters, but no site
  `x ∈ L` and site `y ∈ R`, each in an infinite open cluster, are joined by an open path inside the
  box of radius `n`: the event `zbd_sideHasInfinite L ∩ zbd_sideHasInfinite R` minus
  `zbd_twoScaleMerge L R n`. -/
def zbd_twoScaleError {d : ℕ} (L R : Set (Site d)) (n : ℕ) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  (zbd_sideHasInfinite L ∩ zbd_sideHasInfinite R) \ zbd_twoScaleMerge L R n

lemma zbd_twoScaleMerge_measurableSet {d : ℕ} (L R : Set (Site d)) (n : ℕ) :
    MeasurableSet (zbd_twoScaleMerge L R n) := by
  have heq : zbd_twoScaleMerge L R n = ⋃ x ∈ L, ⋃ y ∈ R,
      {omega | (cluster d omega x).Infinite} ∩
        ({omega | (cluster d omega y).Infinite} ∩ zbd_connectedWithinBox x y n) := by
    ext omega
    simp only [Set.mem_iUnion, exists_prop]
    rfl
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable L) fun x _ =>
    MeasurableSet.biUnion (Set.to_countable R) fun y _ => ?_
  exact (measurableSet_clusterInfinite x).inter
    ((measurableSet_clusterInfinite y).inter (zbd_connectedWithinBox_measurableSet x y n))

lemma zbd_twoScaleError_measurableSet {d : ℕ} (L R : Set (Site d)) (n : ℕ) :
    MeasurableSet (zbd_twoScaleError L R n) :=
  ((zbd_sideHasInfinite_measurableSet L).inter
    (zbd_sideHasInfinite_measurableSet R)).diff
      (zbd_twoScaleMerge_measurableSet L R n)

lemma zbd_connectedWithinBox_mono {d : ℕ} (x y : Site d) :
    Monotone (zbd_connectedWithinBox x y) := by
  rintro n m hnm omega ⟨hx, hy, hxy⟩
  have hbox := box_mono d hnm
  exact ⟨hbox hx, hbox hy, connectedWithin_mono_set omega hbox hxy⟩

lemma zbd_twoScaleMerge_mono {d : ℕ} (L R : Set (Site d)) :
    Monotone (zbd_twoScaleMerge L R) := by
  intro n m hnm omega
  rintro ⟨x, hx, y, hy, hxinf, hyinf, hconn⟩
  exact ⟨x, hx, y, hy, hxinf, hyinf, zbd_connectedWithinBox_mono x y hnm hconn⟩

lemma zbd_twoScaleError_antitone {d : ℕ} (L R : Set (Site d)) :
    Antitone (zbd_twoScaleError L R) := by
  intro n m hnm omega herror
  exact ⟨herror.1, fun hm => herror.2 (zbd_twoScaleMerge_mono L R hnm hm)⟩

lemma zbd_iInter_twoScaleError_subset_atLeastTwo {d : ℕ} (L R : Set (Site d)) :
    (⋂ n, zbd_twoScaleError L R n) ⊆ atLeastTwoInfinite d := by
  intro omega herror
  have hcap := (Set.mem_iInter.mp herror 0).1
  obtain ⟨x, hxL, hxinf⟩ := hcap.1
  obtain ⟨y, hyR, hyinf⟩ := hcap.2
  have hnconn : ¬ Connected d omega x y := by
    intro hconn
    obtain ⟨n, hx, hy, hwithin⟩ := zbd_connectedWithin_box_of_connected omega hconn
    exact (Set.mem_iInter.mp herror n).2
      ⟨x, hxL, y, hyR, hxinf, hyinf, hx, hy, hwithin⟩
  have hcx : cluster d omega x ∈ infiniteClusters d omega := ⟨hxinf, x, rfl⟩
  have hcy : cluster d omega y ∈ infiniteClusters d omega := ⟨hyinf, y, rfl⟩
  have hcne : cluster d omega x ≠ cluster d omega y := by
    intro heq
    have : y ∈ cluster d omega x := heq ▸ self_mem_cluster omega y
    exact hnconn this
  exact (ENat.add_one_le_iff ENat.one_ne_top).2
    (Set.one_lt_encard_iff_nontrivial.mpr ⟨_, hcx, _, hcy, hcne⟩)

lemma zbd_twoScaleError_tendsto_zero (L R : Set (Site 2)) :
    Tendsto (fun n => halfMeasure.real (zbd_twoScaleError L R n)) atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ => halfMeasure (zbd_twoScaleError L R n)) atTop
      (nhds (halfMeasure (⋂ n, zbd_twoScaleError L R n))) := tendsto_measure_iInter_atTop
    (μ := halfMeasure)
    (fun n => (zbd_twoScaleError_measurableSet L R n).nullMeasurableSet)
    (zbd_twoScaleError_antitone L R)
    ⟨0, measure_ne_top halfMeasure _⟩
  have hinter : halfMeasure (⋂ n, zbd_twoScaleError L R n) = 0 :=
    measure_mono_null (zbd_iInter_twoScaleError_subset_atLeastTwo L R)
      zbd_atLeastTwo_halfMeasure_zero
  rw [hinter] at hlim
  exact (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hlim

lemma zbd_exists_diagonal_outerRadius
    (L R : ℕ → Set (Site 2)) :
    ∃ M : ℕ → ℕ, (∀ n, n + 1 ≤ M n) ∧
      Tendsto (fun n => halfMeasure.real (zbd_twoScaleError (L n) (R n) (M n)))
        atTop (nhds 0) := by
  have hex : ∀ n : ℕ, ∃ m : ℕ, n + 1 ≤ m ∧
      halfMeasure.real (zbd_twoScaleError (L n) (R n) m) <
        1 / ((n : ℝ) + 1) := by
    intro n
    have hlim := zbd_twoScaleError_tendsto_zero (L n) (R n)
    exact ((eventually_ge_atTop (n + 1)).and (hlim.eventually_lt_const (by positivity))).exists
  choose M hMge hMsmall using hex
  refine ⟨M, hMge, ?_⟩
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => (hMsmall n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma zbd_twoScale_merge_cover {d : ℕ} (L R : Set (Site d)) (n : ℕ) :
    zbd_sideHasInfinite L ∩ zbd_sideHasInfinite R ⊆
      zbd_twoScaleMerge L R n ∪ zbd_twoScaleError L R n := by
  exact Set.subset_union_right.trans (Set.union_sdiff_self (s := zbd_twoScaleMerge L R n)).ge

lemma zbd_walk_first_hit_fn {omega : ConfigSpace (Sym2 (Site 2))} {x y : Site 2}
    (p : (openSubgraph 2 omega).Walk x y) (f : Site 2 → ℤ) (t : ℤ)
    (hstep : ∀ {u v}, (hypercubicLattice 2).Adj u v → (f u - f v).natAbs ≤ 1)
    (hx : f x < t) (hy : t ≤ f y) :
    ∃ j ≤ p.length, f (p.getVert j) = t ∧ ∀ m < j, f (p.getVert m) < t := by
  have hlen : t ≤ f (p.getVert p.length) := by simpa using hy
  have hex : ∃ m, t ≤ f (p.getVert m) := ⟨p.length, hlen⟩
  let j := Nat.find hex
  have hj : t ≤ f (p.getVert j) := Nat.find_spec hex
  have hjle : j ≤ p.length := Nat.find_le hlen
  have hbelow : ∀ m < j, f (p.getVert m) < t := fun _ hm => not_le.mp (Nat.find_min hex hm)
  refine ⟨j, hjle, le_antisymm ?_ hj, hbelow⟩
  have hj0 : j ≠ 0 := fun h0 => hx.not_ge (by simpa [h0] using hj)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hkt := hbelow k (by omega)
  have hdiff := hstep (p.adj_getVert_succ (i := k) (by omega)).1
  rw [hk, Nat.succ_eq_add_one]
  omega

lemma zbd_connectedWithin_restrict_fn {omega : ConfigSpace (Sym2 (Site 2))}
    {S T : Set (Site 2)} {x y : Site 2} (hxS : x ∈ S) (hyS : y ∈ S)
    (h : ConnectedWithin 2 omega S ⟨x, hxS⟩ ⟨y, hyS⟩)
    (f : Site 2 → ℤ) (t : ℤ)
    (hstep : ∀ {u v}, (hypercubicLattice 2).Adj u v → (f u - f v).natAbs ≤ 1)
    (hx : f x < t) (hy : t ≤ f y)
    (hslab : ∀ z ∈ S, f z ≤ t → z ∈ T) :
    ∃ (u : Site 2) (_ : u ∈ S), f u = t ∧
      ∃ (huT : u ∈ T) (hxT : x ∈ T),
        ConnectedWithin 2 omega T ⟨x, hxT⟩ ⟨u, huT⟩ := by
  obtain ⟨w⟩ := h
  let p : (openSubgraph 2 omega).Walk x y :=
    w.map (SimpleGraph.Embedding.induce S).toHom
  have hmem (m : ℕ) : p.getVert m ∈ S := by
    unfold p
    erw [SimpleGraph.Walk.getVert_map]
    exact (w.getVert m).property
  obtain ⟨j, _, hhit, hbelow⟩ := zbd_walk_first_hit_fn p f t hstep hx hy
  have hprefix : ∀ z ∈ (p.take j).support, z ∈ T := by
    intro z hz
    obtain ⟨m, rfl, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    rw [SimpleGraph.Walk.take_getVert]
    apply hslab _ (hmem _)
    rcases (min_le_left j m).lt_or_eq with hlt | heq
    · exact (hbelow _ hlt).le
    · rw [heq, hhit]
  exact ⟨p.getVert j, hmem j, hhit, hslab _ (hmem j) hhit.le, hslab _ hxS hx.le,
    ⟨(p.take j).induce T hprefix⟩⟩

/-! ## D. Centered sides and rotations -/

/-- The left side of the centered box of radius `n`. -/
def zbd_centeredLeftSide (n : ℕ) : Set (Site 2) :=
  {x | x ∈ box 2 n ∧ x 0 = -(n : ℤ)}

/-- The right side of the centered box of radius `n`. -/
def zbd_centeredRightSide (n : ℕ) : Set (Site 2) :=
  {x | x ∈ box 2 n ∧ x 0 = (n : ℤ)}

/-- The bottom side of the centered box of radius `n`. -/
def zbd_centeredBottomSide (n : ℕ) : Set (Site 2) :=
  {x | x ∈ box 2 n ∧ x 1 = -(n : ℤ)}

/-- The top side of the centered box of radius `n`. -/
def zbd_centeredTopSide (n : ℕ) : Set (Site 2) :=
  {x | x ∈ box 2 n ∧ x 1 = (n : ℤ)}

/-- The inverse quarter turn `rot90Equiv.symm`, as a graph isomorphism from the open subgraph of
  the rotated configuration `kdi_rotConfig omega` onto the open subgraph of `omega`. -/
noncomputable def zbd_rotOpenIso (omega : ConfigSpace (Sym2 (Site 2))) :
    openSubgraph 2 (kdi_rotConfig omega) ≃g openSubgraph 2 omega where
  toEquiv := rot90Equiv.symm
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨hadj, hopen⟩
      refine ⟨(rot90Iso.symm.map_rel_iff (a := x) (b := y)).mp hadj, ?_⟩
      simpa [zrs_rotConfig_apply, StatMech.Lattice.crossEdge, StatMech.Lattice.sym2Congr] using
        hopen
    · rintro ⟨hadj, hopen⟩
      refine ⟨(rot90Iso.symm.map_rel_iff (a := x) (b := y)).mpr hadj, ?_⟩
      simpa [zrs_rotConfig_apply, StatMech.Lattice.crossEdge, StatMech.Lattice.sym2Congr] using
        hopen

lemma zbd_rot_connected_iff (omega : ConfigSpace (Sym2 (Site 2))) (x y : Site 2) :
    Connected 2 (kdi_rotConfig omega) x y ↔
      Connected 2 omega (rot90Inv x) (rot90Inv y) := by
  exact (zbd_rotOpenIso omega).reachable_iff.symm

lemma zbd_rot_clusterInfinite_iff
    (omega : ConfigSpace (Sym2 (Site 2))) (x : Site 2) :
    (cluster 2 (kdi_rotConfig omega) x).Infinite ↔
      (cluster 2 omega (rot90Inv x)).Infinite := by
  let e : Site 2 ≃ Site 2 := rot90Equiv.symm
  have hpre : cluster 2 (kdi_rotConfig omega) x = e ⁻¹' cluster 2 omega (e x) :=
    Set.ext fun y => zbd_rot_connected_iff omega x y
  rw [hpre, ← Equiv.image_symm_eq_preimage]
  exact Set.infinite_image_iff e.symm.injective.injOn

lemma zbd_rotInv_sq (x : Site 2) : rot90Inv (rot90Inv x) = -x := by
  funext i
  fin_cases i <;> simp [rot90Inv]

lemma zbd_neg_mem_box (n : ℕ) {x : Site 2} (h : x ∈ box 2 n) : -x ∈ box 2 n := by
  rw [mem_box] at h ⊢
  intro i
  simpa using h i

/-- A site set `S` meets an infinite cluster of the quarter-turned configuration
  `kdi_rotConfig omega` iff `rot90Fun ⁻¹' S` meets an infinite cluster of `omega`. -/
private lemma zbd_rotConfig_mem_sideHasInfinite_iff (omega : ConfigSpace (Sym2 (Site 2)))
    (S : Set (Site 2)) :
    kdi_rotConfig omega ∈ zbd_sideHasInfinite S ↔
      omega ∈ zbd_sideHasInfinite (rot90Fun ⁻¹' S) := by
  constructor
  · rintro ⟨x, hx, hinf⟩
    refine ⟨rot90Inv x, ?_, (zbd_rot_clusterInfinite_iff omega x).mp hinf⟩
    have hfx : rot90Fun (rot90Inv x) = x := Equiv.apply_symm_apply rot90Equiv x
    rw [Set.mem_preimage, hfx]
    exact hx
  · rintro ⟨y, hy, hinf⟩
    refine ⟨rot90Fun y, hy, ?_⟩
    have hiy : rot90Inv (rot90Fun y) = y := Equiv.symm_apply_apply rot90Equiv y
    rw [zbd_rot_clusterInfinite_iff, hiy]
    exact hinf

lemma zbd_centered_opposite_rotation (n : ℕ) :
    zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 1 =
      zbd_sideHasInfinite (zbd_centeredRightSide n) := by
  ext omega
  change kdi_rotConfig (kdi_rotConfig omega) ∈
      zbd_sideHasInfinite (zbd_centeredLeftSide n) ↔ _
  rw [zbd_rotConfig_mem_sideHasInfinite_iff, zbd_rotConfig_mem_sideHasInfinite_iff]
  have hside : rot90Fun ⁻¹' (rot90Fun ⁻¹' zbd_centeredLeftSide n) =
      zbd_centeredRightSide n := by
    ext y
    simp [zbd_centeredLeftSide, zbd_centeredRightSide, rot90Fun, mem_box, Fin.forall_fin_two]
  rw [hside]

lemma zbd_rotInv_cube (x : Site 2) :
    rot90Inv (rot90Inv (rot90Inv x)) = rot90Fun x := by
  funext i
  fin_cases i <;> simp [rot90Inv, rot90Fun]

lemma zbd_rotFun_cube (x : Site 2) :
    rot90Fun (rot90Fun (rot90Fun x)) = rot90Inv x := by
  funext i
  fin_cases i <;> simp [rot90Inv, rot90Fun]

lemma zbd_centered_top_rotation (n : ℕ) :
    zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 2 =
      zbd_sideHasInfinite (zbd_centeredTopSide n) := by
  ext omega
  change kdi_rotConfig omega ∈ zbd_sideHasInfinite (zbd_centeredLeftSide n) ↔ _
  rw [zbd_rotConfig_mem_sideHasInfinite_iff]
  have hside : rot90Fun ⁻¹' zbd_centeredLeftSide n = zbd_centeredTopSide n := by
    ext y
    simp [zbd_centeredLeftSide, zbd_centeredTopSide, rot90Fun, mem_box, Fin.forall_fin_two,
      and_comm]
  rw [hside]

lemma zbd_centered_bottom_rotation (n : ℕ) :
    zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 3 =
      zbd_sideHasInfinite (zbd_centeredBottomSide n) := by
  ext omega
  change kdi_rotConfig (kdi_rotConfig (kdi_rotConfig omega)) ∈
      zbd_sideHasInfinite (zbd_centeredLeftSide n) ↔ _
  rw [zbd_rotConfig_mem_sideHasInfinite_iff, zbd_rotConfig_mem_sideHasInfinite_iff,
    zbd_rotConfig_mem_sideHasInfinite_iff]
  have hside : rot90Fun ⁻¹' (rot90Fun ⁻¹' (rot90Fun ⁻¹' zbd_centeredLeftSide n)) =
      zbd_centeredBottomSide n := by
    ext y
    simp [zbd_centeredLeftSide, zbd_centeredBottomSide, rot90Fun, mem_box, Fin.forall_fin_two,
      and_comm, neg_eq_iff_eq_neg]
  rw [hside]

lemma zbd_boundaryInfinite_mem_sideUnion (n : ℕ)
    {omega : ConfigSpace (Sym2 (Site 2))} {z : Site 2}
    (hzbox : z ∈ box 2 n) (hzinf : (cluster 2 omega z).Infinite)
    (hbd : ∃ i : Fin 2, (z i).natAbs = n) :
    omega ∈ zbd_sideHasInfinite (zbd_centeredLeftSide n) ∪
      zbd_sideHasInfinite (zbd_centeredRightSide n) ∪
      zbd_sideHasInfinite (zbd_centeredTopSide n) ∪
      zbd_sideHasInfinite (zbd_centeredBottomSide n) := by
  obtain ⟨i, hi⟩ := hbd
  fin_cases i <;> rcases Int.natAbs_eq_iff.mp hi with h | h
  · exact Or.inl (Or.inl (Or.inr ⟨z, ⟨hzbox, h⟩, hzinf⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨z, ⟨hzbox, h⟩, hzinf⟩))
  · exact Or.inl (Or.inr ⟨z, ⟨hzbox, h⟩, hzinf⟩)
  · exact Or.inr ⟨z, ⟨hzbox, h⟩, hzinf⟩

lemma zbd_boxHitsInfinite_subset_centeredSideUnion (n : ℕ) :
    zbd_boxHitsInfinite n ⊆
      zbd_sideHasInfinite (zbd_centeredLeftSide n) ∪
      zbd_sideHasInfinite (zbd_centeredRightSide n) ∪
      zbd_sideHasInfinite (zbd_centeredTopSide n) ∪
      zbd_sideHasInfinite (zbd_centeredBottomSide n) := by
  rintro omega ⟨x, hxbox, hxinf⟩
  obtain ⟨y, hybox, ⟨w⟩⟩ := (cluster_infinite_iff omega x).mp hxinf n
  obtain ⟨e, he, hin, hout⟩ := w.exists_boundary_dart (box 2 n) hxbox hybox
  have hconn : Connected 2 omega x e.fst :=
    SimpleGraph.Walk.reachable_of_mem_support w.start_mem_support
      (w.dart_fst_mem_support_of_mem_darts he)
  rw [cluster_eq_of_connected hconn] at hxinf
  apply zbd_boundaryInfinite_mem_sideUnion n hin hxinf
  rw [mem_box] at hout
  push Not at hout
  obtain ⟨i, hi⟩ := hout
  have hle := mem_box.mp hin i
  have hdiff := bxa_adj_coord_diff_le e.adj.1 i
  exact ⟨i, by omega⟩

lemma zbd_centeredSide_union_tendsto
    (hpos : 0 < halfMeasure.real (Universality.percolationEvent 2)) :
    Tendsto (fun n =>
      halfMeasure.real
        (zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 0 ∪
          zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 1 ∪
          zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 2 ∪
          zrs_sideFamily (zbd_sideHasInfinite (zbd_centeredLeftSide n)) 3))
      atTop (nhds 1) := by
  have hlower := zbd_boxHitsInfinite_tendsto_one hpos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
  · intro n
    apply measureReal_mono (h₂ := measure_ne_top halfMeasure _)
    simpa [zbd_centered_opposite_rotation n, zbd_centered_top_rotation n,
      zbd_centered_bottom_rotation n] using
        (zbd_boxHitsInfinite_subset_centeredSideUnion n)
  · intro n
    exact measureReal_le_one

lemma zbd_natAbs_le_iff (x : ℤ) (n : ℕ) :
    x.natAbs ≤ n ↔ -(n : ℤ) ≤ x ∧ x ≤ n := by
  rw [show x.natAbs ≤ n ↔ |x| ≤ (n : ℤ) from by
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.symm]
  exact abs_le

lemma zbd_mem_box_iff_rect (n : ℕ) (x : Site 2) :
    x ∈ box 2 n ↔ x ∈ StatMech.RSW.Box.rect (-(n : ℤ)) n (-(n : ℤ)) n := by
  rw [mem_box, StatMech.RSW.Box.mem_rect]
  constructor
  · intro h
    have h0 : -(n : ℤ) ≤ x 0 ∧ x 0 ≤ n := (zbd_natAbs_le_iff (x 0) n).mp (h 0)
    have h1 : -(n : ℤ) ≤ x 1 ∧ x 1 ≤ n := (zbd_natAbs_le_iff (x 1) n).mp (h 1)
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · rintro ⟨h0l, h0r, h1l, h1r⟩ i
    fin_cases i
    · exact (zbd_natAbs_le_iff (x 0) n).mpr ⟨h0l, h0r⟩
    · exact (zbd_natAbs_le_iff (x 1) n).mpr ⟨h1l, h1r⟩

lemma zbd_horizontalCrossing_of_centeredSide_connection
    (n M : ℕ) (hn : 0 < n) (hnM : n ≤ M)
    {omega : ConfigSpace (Sym2 (Site 2))}
    {x y : Site 2} (hx : x ∈ zbd_centeredLeftSide n)
    (hy : y ∈ zbd_centeredRightSide n)
    (hconn : ConnectedWithin 2 omega (box 2 M)
      ⟨x, by exact box_mono 2 hnM hx.1⟩ ⟨y, by exact box_mono 2 hnM hy.1⟩) :
    StatMech.RSW.Box.HorizontalCrossing omega (-(n : ℤ)) n (-(M : ℤ)) M := by
  let S : Set (Site 2) := box 2 M
  let T1 : Set (Site 2) := {z | z ∈ S ∧ z 0 ≤ (n : ℤ)}
  have hxS : x ∈ S := box_mono 2 hnM hx.1
  have hyS : y ∈ S := box_mono 2 hnM hy.1
  obtain ⟨u, huS, hu0, huT1, hxT1, hxu⟩ :=
    bxa_connectedWithin_restrict (S := S) (T := T1) hxS hyS hconn 0 (n : ℤ)
      (by rw [hx.2]; omega) (by rw [hy.2])
      (fun z hz hzn => ⟨hz, hzn⟩)
  let T : Set (Site 2) := StatMech.RSW.Box.rect (-(n : ℤ)) n (-(M : ℤ)) M
  have hnegStep : ∀ {a b : Site 2}, (hypercubicLattice 2).Adj a b →
      ((-a 0) - (-b 0)).natAbs ≤ 1 := by
    intro a b hab
    rw [show (-a 0) - (-b 0) = -(a 0 - b 0) by ring, Int.natAbs_neg]
    exact bxa_adj_coord_diff_le hab 0
  obtain ⟨v, hvT1, hv0, hvT, huT, huv⟩ :=
    zbd_connectedWithin_restrict_fn (S := T1) (T := T) huT1 hxT1 hxu.symm
      (fun z => -z 0) (n : ℤ) hnegStep
      (by rw [hu0]; omega)
      (by rw [hx.2]; omega)
      (fun z hz hza => by
        have hzbox : z ∈ box 2 M := hz.1
        have hzrect := (zbd_mem_box_iff_rect M z).mp hzbox
        rw [StatMech.RSW.Box.mem_rect] at hzrect ⊢
        constructor
        · change -z 0 ≤ (n : ℤ) at hza
          omega
        · exact ⟨hz.2, hzrect.2.2.1, hzrect.2.2.2⟩)
  refine ⟨⟨v, ?_⟩, ⟨u, ?_⟩, ?_⟩
  · exact ⟨hvT, by change v 0 = -(n : ℤ); omega⟩
  · exact ⟨huT, hu0⟩
  · simpa [T] using huv.symm

lemma zbd_centeredMerge_subset_horizontalCrossing
    (n M : ℕ) (hn : 0 < n) (hnM : n ≤ M) :
    zbd_twoScaleMerge (zbd_centeredLeftSide n) (zbd_centeredRightSide n) M ⊆
      StatMech.RSW.Box.horizontalCrossingEvent (-(n : ℤ)) n (-(M : ℤ)) M := by
  rintro omega ⟨x, hx, y, hy, _hxinf, _hyinf, hconn⟩
  obtain ⟨hxM, hyM, hwithin⟩ := hconn
  apply zbd_horizontalCrossing_of_centeredSide_connection n M hn hnM hx hy
  simpa using hwithin

/-- The geometric data `ZhangGeometricData halfMeasure A B` for Zhang's argument, under Bernoulli
  bond percolation `halfMeasure` at `p = 1/2` and for the target events `A n ∪ B n`: its side
  events are the four quarter-turn copies of the event that some site of `L n` is in an infinite
  cluster, its error events are the two-scale errors `zbd_twoScaleError (L n) (R n) (M n)`, and it
  is built from the given bounds. -/
noncomputable def zbd_geometricData_of_twoScale
    {A B : ℕ → Set (ConfigSpace (Sym2 (Site 2)))}
    (L R : ℕ → Set (Site 2)) (M : ℕ → ℕ)
    (hbaseInc : ∀ n, IsIncreasing (zbd_sideHasInfinite (L n)))
    (hbaseM : ∀ n, MeasurableSet (zbd_sideHasInfinite (L n)))
    (hopp : ∀ n,
      zrs_sideFamily (zbd_sideHasInfinite (L n)) 1 = zbd_sideHasInfinite (R n))
    (herr : Tendsto (fun n =>
      halfMeasure.real (zbd_twoScaleError (L n) (R n) (M n))) atTop (nhds 0))
    (hunion : Tendsto (fun n =>
      halfMeasure.real
        (zrs_sideFamily (zbd_sideHasInfinite (L n)) 0 ∪
          zrs_sideFamily (zbd_sideHasInfinite (L n)) 1 ∪
          zrs_sideFamily (zbd_sideHasInfinite (L n)) 2 ∪
          zrs_sideFamily (zbd_sideHasInfinite (L n)) 3)) atTop (nhds 1))
    (hcross : ∀ n, zbd_twoScaleMerge (L n) (R n) (M n) ⊆ A n ∪ B n) :
    ZhangGeometricData halfMeasure A B := by
  apply zrs_geometricData_of_remaining
    (fun n => zbd_sideHasInfinite (L n))
    (fun n => zbd_twoScaleError (L n) (R n) (M n))
    hbaseInc hbaseM herr hunion
  intro n omega hcap
  have hcap' : omega ∈ zbd_sideHasInfinite (L n) ∩ zbd_sideHasInfinite (R n) := by
    simpa [hopp n] using hcap
  rcases zbd_twoScale_merge_cover (L n) (R n) (M n) hcap' with hmerge | herror
  · exact Or.inl (hcross n hmerge)
  · exact Or.inr herror

end StatMech.TwoDim
