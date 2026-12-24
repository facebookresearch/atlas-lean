/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.Linarith

/-!
# Asymptotic matching of sequences with relatively compact ranges

Match terms of one sequence bijectively with terms of another. Early outliers do not affect
the limiting upper distance. The best such distance is the Hausdorff distance between the
sets of subsequential limits. One-way selections are built near cluster points; the
relation-preserving Schröder–Bernstein theorem combines them into one permutation.
-/

public section

open Filter Set Topology

namespace Metric

variable {X : Type*} [MetricSpace X]

private abbrev cp (x : ℕ → X) := {a | MapClusterPt a atTop x}
private abbrev compactRangeClosure (x : ℕ → X) := IsCompact (closure (range x))

private lemma closed_cp (x : ℕ → X) : IsClosed (cp x) := isClosed_setOfPred_clusterPt

private lemma compact_cp {x : ℕ → X} (hx : compactRangeClosure x) : IsCompact (cp x) :=
  hx.of_isClosed_subset (closed_cp _) (fun _ ha ↦ ha.mem_closure_of_mem (range x) range_mem_map)

private lemma nonempty_cp {x : ℕ → X} (hx : compactRangeClosure x) : (cp x).Nonempty := by
  obtain ⟨a, _, ha⟩ := hx.exists_mapClusterPt (u := x) (f := atTop)
    (le_principal_iff.mpr (mem_of_superset range_mem_map subset_closure))
  exact ⟨a,ha⟩

private lemma approach {x : ℕ → X} (hx : compactRangeClosure x) :
    Tendsto (fun n ↦ infDist (x n) (cp x)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun t ht ↦ Eventually.of_forall (fun _ ↦ ht.trans_le infDist_nonneg), fun t ht ↦ ?_⟩
  by_contra! h
  have hf : ∃ᶠ n : ℕ in atTop, x n ∈ closure (range x) ∩ {a | t ≤ infDist a (cp x)} := by
    apply h.mono; intro n hn; exact ⟨subset_closure (mem_range_self n), hn⟩
  obtain ⟨a, ha, hc⟩ := (hx.inter_right (isClosed_le continuous_const (continuous_infDist_pt _)))
    |>.exists_mapClusterPt_of_frequently hf
  have hle := ha.2
  change t ≤ infDist a (cp x) at hle
  rw [infDist_zero_of_mem (show a ∈ cp x from hc)] at hle
  exact ht.not_ge hle

private lemma select {R : ℕ → ℕ → Prop} (h : ∀ i, ∃ᶠ j : ℕ in atTop, R i j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, R i (f i) := by
  choose F hn hR using fun i ↦ frequently_atTop.mp (h i)
  let f : ℕ → ℕ := Nat.rec (F 0 0) (fun n prev ↦ F (n+1) (prev+1))
  refine ⟨f, strictMono_nat_of_lt_succ (fun n ↦ hn (n+1) (f n+1)), ?_⟩
  intro i; cases i with
  | zero => exact hR 0 0
  | succ n => exact hR _ _

private lemma inject_near {x y : ℕ → X} (hx : compactRangeClosure x) (hy : compactRangeClosure y)
    {δ : ℕ → ℝ} (hδ : ∀ i, 0 < δ i) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i,
      dist (x i) (y (f i)) ≤ hausdorffDist (cp x) (cp y) + (infDist (x i) (cp x) + δ i) := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_cp hx) (nonempty_cp hy)
    (compact_cp hx).isBounded (compact_cp hy).isBounded
  apply select (R := fun i j ↦ dist (x i) (y j) ≤
    hausdorffDist (cp x) (cp y) + (infDist (x i) (cp x) + δ i))
  intro i
  obtain ⟨a,ha,hd⟩ := (compact_cp hx).exists_infDist_eq_dist (nonempty_cp hx) (x i)
  obtain ⟨b,hb,he⟩ := (compact_cp hy).exists_infDist_eq_dist (nonempty_cp hy) a
  have hB := mapClusterPt_iff_frequently.mp hb (ball b (δ i)) (ball_mem_nhds b (hδ i))
  apply hB.mono; intro j hj
  have hz := infDist_le_hausdorffDist_of_mem ha hfin
  have H : dist b (y j) < δ i := by simpa only [mem_ball, dist_comm b] using hj
  linarith only [hd, he, hz, H, dist_triangle (x i) a (y j), dist_triangle a b (y j)]

/-- **A permutation matching two sequences with pointwise error allowances.**
Let $A,B$ be the subsequential limit sets of sequences $x,y$ with compact range closures
in a metric space. Fix arbitrary positive tolerances $s_i,t_j$. There is a permutation
$e$ of the natural numbers for which each matched distance $d(x_i,y_{e(i)})$ is at most
$d_H(A,B)+\max\{d(x_i,A)+s_i,d(y_{e(i)},B)+t_{e(i)}\}$.

Source: proved here. -/
theorem exists_perm_dist_le_hausdorffDist_cluster (x y : ℕ → X) (hx : IsCompact (closure (range x)))
    (hy : IsCompact (closure (range y))) {s t : ℕ → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ j, 0 < t j) :
    let A := {a | MapClusterPt a atTop x}
    let B := {b | MapClusterPt b atTop y}
    ∃ e : Equiv.Perm ℕ, ∀ i, dist (x i) (y (e i)) ≤ hausdorffDist A B +
      max (infDist (x i) A + s i) (infDist (y (e i)) B + t (e i)) := by
  intro A B
  obtain ⟨f,hf,h₁⟩ := inject_near hx hy hs
  obtain ⟨g,hg,h₂⟩ := inject_near hy hx ht
  let R (i j : ℕ) := dist (x i) (y j) ≤ hausdorffDist A B +
    max (infDist (x i) A + s i) (infDist (y j) B + t j)
  obtain ⟨e,he,H⟩ := Function.Embedding.schroeder_bernstein_of_rel hf.injective hg.injective R
    (fun i ↦ (h₁ i).trans (add_le_add_right (le_max_left ..) _)) (fun j ↦ by
      have h := h₂ j; rw [dist_comm, hausdorffDist_comm] at h
      exact h.trans (add_le_add_right (le_max_right ..) _))
  exact ⟨Equiv.ofBijective e he,H⟩

private abbrev withinError (x y : ℕ → X) (e : Equiv.Perm ℕ) (r : ℝ) :=
  ∀ v > r, ∀ᶠ n in atTop, dist (x n) (y (e n)) < v

private lemma within_inv {x y : ℕ → X} {r : ℝ} {e : Equiv.Perm ℕ} (h : withinError x y e r) :
    withinError y x e.symm r := by
  intro v hv
  simpa only [e.apply_symm_apply, dist_comm] using
    e.symm.injective.nat_tendsto_atTop.eventually (h v hv)

private lemma cluster_partner {x y : ℕ → X} (hy : compactRangeClosure y) {e : Equiv.Perm ℕ} {r : ℝ}
    (h : withinError x y e r) {a : X} (ha : a ∈ cp x) : ∃ b ∈ cp y, dist a b ≤ r := by
  obtain ⟨φ,hφ,hxφ⟩ := ha.tendsto_subseq
  obtain ⟨b,_,ψ,hψ,hyψ⟩ := hy.tendsto_subseq (x := fun n ↦ y (e (φ n)))
    (fun n ↦ subset_closure (mem_range_self _))
  have hθ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have he := e.injective.nat_tendsto_atTop.comp hθ
  refine ⟨b, MapClusterPt.of_comp he hyψ.mapClusterPt, ?_⟩
  have H := (hxφ.comp hψ.tendsto_atTop).dist hyψ
  by_contra! hr
  obtain ⟨v,hv,hv'⟩ := exists_between hr
  exact hv'.not_ge (le_of_tendsto H ((hθ.eventually (h v hv)).mono (fun _ hn ↦ hn.le)))

private lemma within_iff {x y : ℕ → X} (hx : compactRangeClosure x) (hy : compactRangeClosure y)
    (e : Equiv.Perm ℕ) (r : ℝ) : withinError x y e r ↔
      limsup (fun n ↦ dist (x n) (y (e n))) atTop ≤ r := by
  obtain ⟨C,hC⟩ := isBounded_iff.mp (hx.isBounded.union hy.isBounded)
  have hB : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (x n) (y (e n))) :=
    isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall (fun n ↦
      hC (Or.inl (subset_closure (mem_range_self n))) (Or.inr (subset_closure (mem_range_self _)))))
  exact (limsup_le_iff (isCoboundedUnder_le_of_le _ (fun n ↦ dist_nonneg)) hB).symm

/-- **Least asymptotic matching error equals the Hausdorff distance of cluster sets.**
For two sequences with compact range closures in a metric space, permute the indices of
the second sequence and take the limit superior of the distances between corresponding
terms. The least value over all permutations is attained and is exactly the Hausdorff
distance between the two sets of subsequential limits.

Source: proved here. -/
theorem isLeast_limsup_perm_dist (x y : ℕ → X) (hx : IsCompact (closure (range x)))
    (hy : IsCompact (closure (range y))) :
    IsLeast (range (fun e : Equiv.Perm ℕ ↦ limsup (fun n ↦ dist (x n) (y (e n))) atTop))
      (hausdorffDist {a | MapClusterPt a atTop x} {b | MapClusterPt b atTop y}) := by
  let A := cp x
  let B := cp y
  let H := hausdorffDist A B
  have low (e : Equiv.Perm ℕ) : H ≤ limsup (fun n ↦ dist (x n) (y (e n))) atTop := by
    have h := (within_iff hx hy e _).mpr le_rfl
    obtain ⟨a,ha⟩ := nonempty_cp hx
    obtain ⟨b,_,hb⟩ := cluster_partner hy h ha
    apply hausdorffDist_le_of_mem_dist (dist_nonneg.trans hb) (fun _ hc ↦ cluster_partner hy h hc)
    intro c hc; obtain ⟨d,hd,he⟩ := cluster_partner hx (within_inv h) hc
    exact ⟨d,hd,by simpa only [dist_comm] using he⟩
  refine ⟨?_, fun _ ⟨e,he⟩ ↦ he ▸ low e⟩
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  obtain ⟨e,he⟩ := exists_perm_dist_le_hausdorffDist_cluster x y hx hy hpos hpos
  refine ⟨e, le_antisymm ((within_iff hx hy e H).mp ?_) (low e)⟩
  have h₁ := (approach hx).add hd
  have h₂ := ((approach hy).add hd).comp e.injective.nat_tendsto_atTop
  have h₃ := tendsto_const_nhds (x := H) |>.add (h₁.max h₂)
  intro v hv
  have hlim : H + max (0+0 : ℝ) (0+0) < v := by simpa using hv
  filter_upwards [h₃.eventually_lt_const hlim] with n hn
  exact (he n).trans_lt hn

/-- **Sequences with the same cluster set can be matched at vanishing distance.**
For two sequences whose ranges have compact closures in a metric space, their subsequential
limit sets coincide if and only if a permutation of the second sequence makes the distances
between corresponding terms tend to zero.

Source: proved here. -/
theorem exists_perm_dist_tendsto_zero_iff_cluster_eq (x y : ℕ → X)
    (hx : IsCompact (closure (range x))) (hy : IsCompact (closure (range y))) :
    (∃ e : Equiv.Perm ℕ, Tendsto (fun n ↦ dist (x n) (y (e n))) atTop (𝓝 0)) ↔
      {a | MapClusterPt a atTop x} = {b | MapClusterPt b atTop y} := by
  have h := isLeast_limsup_perm_dist x y hx hy
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_cp hx) (nonempty_cp hy)
    (compact_cp hx).isBounded (compact_cp hy).isBounded
  have hz := (closed_cp x).hausdorffDist_zero_iff_eq (closed_cp y) hfin
  constructor
  · rintro ⟨e,he⟩
    apply hz.mp; apply le_antisymm _ hausdorffDist_nonneg
    exact (h.2 (mem_range_self e)).trans ((within_iff hx hy e 0).mp (fun v hv ↦
      he.eventually_lt_const hv))
  · intro heq
    obtain ⟨e,he⟩ := h.1
    rw [hz.mpr heq] at he
    exact ⟨e,tendsto_order.mpr ⟨fun v hv ↦ Eventually.of_forall (fun _ ↦ hv.trans_le dist_nonneg),
      (within_iff hx hy e 0).mpr he.le⟩⟩

end Metric
