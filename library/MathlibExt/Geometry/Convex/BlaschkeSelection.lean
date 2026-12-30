/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Topology.ScottishBook42
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Blaschke selection theorem

Every sequence of nonempty compact convex subsets of $\mathbb{R}^n$ lying in a fixed closed ball has
a subsequence converging in the Hausdorff metric to a nonempty compact convex set in that ball.
Equivalently, closed bounded subsets of the space of nonempty compact convex sets with the Hausdorff
metric are compact.

The Hausdorff distance is Mathlib's `Metric.hausdorffDist`. For nonempty compact sets in a real
normed space it is the infimum of the $\varepsilon \ge 0$ with $K \subseteq L + \varepsilon B$ and
$L \subseteq K + \varepsilon B$, where $B$ is the closed unit ball (`hausdorffDist_eq_sInf`). The
space of nonempty compact convex sets with the Hausdorff metric is Mathlib's `ConvexBody`.

## Main results

* `hausdorffDist_eq_sInf`: the Hausdorff distance of two nonempty compact sets as an infimum of
  Minkowski-sum inclusions.
* `exists_subseq_tendsto_hausdorffDist`: the selection theorem for nonempty compact convex subsets
  of a compact set in a real normed space.
* `blaschke_selection`: the Blaschke selection theorem in $\mathbb{R}^n$.
* `properSpace_convexBody`: the convex bodies of a proper real normed space form a proper metric
  space; `isCompact_of_isClosed_of_isBounded`: closed bounded sets of convex bodies in
  $\mathbb{R}^n$ are compact.

## References

* [W. Blaschke, *Kreis und Kugel* (§15 I, p. 43, §17 IV, pp. 59–60, and §18 I,
  p. 62)][blaschke1916kreis]
-/

@[expose] public section

open Set Metric Filter Topology TopologicalSpace
open scoped Pointwise

namespace MathlibExt.Geometry.Convex.BlaschkeSelection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- A set lies in the closed `ε`-neighbourhood `T + ε • B` of a nonempty compact set `T`, with `B`
-- the closed unit ball and `0 ≤ ε`, exactly when each of its points is within `ε` of `T`.
private theorem subset_add_smul_closedBall_iff {S T : Set E} (hT : IsCompact T)
    (hT' : T.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    S ⊆ T + ε • closedBall (0 : E) 1 ↔ ∀ x ∈ S, infDist x T ≤ ε := by
  rw [smul_unitClosedBall_of_nonneg hε, Set.subset_def]
  refine forall₂_congr fun x _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    calc infDist (y + z) T ≤ dist (y + z) y := infDist_le_dist_of_mem hy
      _ = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ ε := mem_closedBall_zero_iff.mp hz
  · obtain ⟨y, hy, hxy⟩ := hT.exists_infDist_eq_dist hT' x
    refine ⟨y, hy, x - y, mem_closedBall_zero_iff.mpr ?_, add_sub_cancel y x⟩
    rw [← dist_eq_norm, ← hxy]
    exact h

/-- **The Hausdorff distance through Minkowski sums.** Let $E$ be a real normed space, $B$ its
closed unit ball, and $K, L \subseteq E$ nonempty compact sets. Then the Hausdorff distance of $K$
and $L$ is
$$d_H(K, L) = \inf\{\varepsilon \ge 0 : K \subseteq L + \varepsilon B \text{ and }
L \subseteq K + \varepsilon B\}.$$

Source: derived here. -/
theorem hausdorffDist_eq_sInf {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hK' : K.Nonempty) (hL' : L.Nonempty) :
    hausdorffDist K L = sInf {ε : ℝ | 0 ≤ ε ∧ K ⊆ L + ε • closedBall (0 : E) 1 ∧
      L ⊆ K + ε • closedBall (0 : E) 1} := by
  have fin : hausdorffEDist K L ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK' hL' hK.isBounded hL.isBounded
  have hset : {ε : ℝ | 0 ≤ ε ∧ K ⊆ L + ε • closedBall (0 : E) 1 ∧
      L ⊆ K + ε • closedBall (0 : E) 1} = Ici (hausdorffDist K L) := by
    ext ε
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hε, h1, h2⟩
      exact hausdorffDist_le_of_infDist hε ((subset_add_smul_closedBall_iff hL hL' hε).1 h1)
        ((subset_add_smul_closedBall_iff hK hK' hε).1 h2)
    · intro h
      have hε := hausdorffDist_nonneg.trans h
      refine ⟨hε, (subset_add_smul_closedBall_iff hL hL' hε).2 fun x hx =>
        (infDist_le_hausdorffDist_of_mem hx fin).trans h,
        (subset_add_smul_closedBall_iff hK hK' hε).2 fun x hx => ?_⟩
      rw [hausdorffDist_comm] at h
      exact (infDist_le_hausdorffDist_of_mem hx (by rwa [hausdorffEDist_comm])).trans h
  rw [hset, csInf_Ici]

/-- **Selection theorem for compact convex sets in a compact set.** Let $E$ be a real normed space
and $S \subseteq E$ a compact set. Every sequence $(K_j)_{j \in \mathbb{N}}$ of nonempty compact
convex subsets of $S$ has a subsequence $(K_{\varphi(m)})_m$, with $\varphi$ strictly increasing,
that converges in the Hausdorff distance to a nonempty compact convex set $L \subseteq S$:
$d_H(K_{\varphi(m)}, L) \to 0$ as $m \to \infty$.

Source: derived here. -/
theorem exists_subseq_tendsto_hausdorffDist {S : Set E} (hS : IsCompact S) (K : ℕ → Set E)
    (hKc : ∀ j, IsCompact (K j)) (hKcv : ∀ j, Convex ℝ (K j)) (hKne : ∀ j, (K j).Nonempty)
    (hKS : ∀ j, K j ⊆ S) :
    ∃ L : Set E, IsCompact L ∧ Convex ℝ L ∧ L.Nonempty ∧ L ⊆ S ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun m => hausdorffDist (K (φ m)) L) atTop (𝓝 0) := by
  let X : ℕ → NonemptyCompacts E := fun j => ⟨⟨K j, hKc j⟩, hKne j⟩
  obtain ⟨C, ⟨hCS, hCcv⟩, φ, hφ, hlim⟩ :=
    (MathlibExt.Topology.ScottishBook42Wanted.isCompact_convexCompacts hS).tendsto_subseq
      (x := X) fun j => ⟨hKS j, hKcv j⟩
  refine ⟨C, C.isCompact, hCcv, C.nonempty, hCS, φ, hφ, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.1 hlim).congr fun m => ?_
  rw [Function.comp_apply, TopologicalSpace.NonemptyCompacts.dist_eq]
  rfl

/-- **Blaschke selection theorem.** Let $n \ge 1$ and $R > 0$, and let $(K_j)_{j \in \mathbb{N}}$
be a sequence of nonempty compact convex subsets of Euclidean space $\mathbb{R}^n$, all contained in
the closed ball $\overline{B}(0, R)$. Then there are a strictly increasing $\varphi$ and a nonempty
compact convex set $K \subseteq \overline{B}(0, R)$ such that $d_H(K_{\varphi(m)}, K) \to 0$ as
$m \to \infty$, where $d_H$ is the Hausdorff distance.

The hypotheses $n \ge 1$ and $R > 0$ are kept from the statement formalized here; the conclusion
holds without them (`exists_subseq_tendsto_hausdorffDist`).

Source: [W. Blaschke, *Kreis und Kugel* (§15 I, p. 43, §17 IV, pp. 59–60, and §18 I,
p. 62)][blaschke1916kreis], which states it for $n = 3$, for convex bodies in space (bounded,
closed, convex point sets) and with uniform boundedness as lying in a common cube or ball, in the
form that a convergent sequence can be picked out of any infinite set of such bodies; the case of
general $n$, the form for a sequence and its subsequences, and the containment
$K \subseteq \overline{B}(0, R)$ are derived here. -/
theorem blaschke_selection (n : ℕ) (_hn : 1 ≤ n) {R : ℝ} (_hR : 0 < R)
    (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hKc : ∀ j, IsCompact (K j))
    (hKcv : ∀ j, Convex ℝ (K j)) (hKne : ∀ j, (K j).Nonempty)
    (hKR : ∀ j, K j ⊆ closedBall 0 R) :
    ∃ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L ∧ Convex ℝ L ∧ L.Nonempty ∧
      L ⊆ closedBall 0 R ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun m => hausdorffDist (K (φ m)) L) atTop (𝓝 0) :=
  exists_subseq_tendsto_hausdorffDist (isCompact_closedBall 0 R) K hKc hKcv hKne hKR

/-- **The convex bodies of a proper space form a proper space.** Let $E$ be a real normed space in
which closed balls are compact. Then the space `ConvexBody E` of nonempty compact convex subsets of
$E$, with the Hausdorff metric, is a proper metric space: its closed balls are compact.

Source: derived here. -/
instance properSpace_convexBody [ProperSpace E] : ProperSpace (ConvexBody E) := by
  let ι : ConvexBody E → NonemptyCompacts E := fun K => ⟨⟨K, K.isCompact⟩, K.nonempty⟩
  have hι : Isometry ι := Isometry.of_dist_eq fun K L => by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    exact ConvexBody.hausdorffDist_coe K L
  refine ⟨fun K₀ r => ?_⟩
  rw [hι.isEmbedding.isCompact_iff]
  have himage : ι '' closedBall K₀ r =
      closedBall (ι K₀) r ∩ {X : NonemptyCompacts E | Convex ℝ (X : Set E)} := by
    ext X
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact ⟨by rwa [mem_closedBall, hι.dist_eq], K.convex⟩
    · rintro ⟨hX, hXc⟩
      exact ⟨⟨X, hXc, X.isCompact, X.nonempty⟩, by rwa [mem_closedBall, ← hι.dist_eq], rfl⟩
  have hthick : IsCompact (cthickening r (K₀ : Set E)) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening K₀.isBounded.cthickening
  rw [himage]
  refine (MathlibExt.Topology.ScottishBook42Wanted.isCompact_convexCompacts
    hthick).of_isClosed_subset
    (isClosed_closedBall.inter MathlibExt.Topology.ScottishBook42Wanted.isClosed_convex) ?_
  rintro X ⟨hX, hXc⟩
  refine ⟨fun x hx => ?_, hXc⟩
  have hd : hausdorffDist (X : Set E) K₀ ≤ r := by
    rwa [mem_closedBall, TopologicalSpace.NonemptyCompacts.dist_eq] at hX
  obtain ⟨y, hy, hxy⟩ := K₀.isCompact.exists_infDist_eq_dist K₀.nonempty x
  refine mem_cthickening_of_dist_le x y r _ hy ?_
  rw [← hxy]
  exact (infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded
    X.nonempty K₀.nonempty X.isCompact.isBounded K₀.isBounded)).trans hd

/-- **Closed bounded sets of convex bodies are compact.** Let $n \ge 1$. In the space of nonempty
compact convex subsets of Euclidean space $\mathbb{R}^n$ with the Hausdorff metric (`ConvexBody`),
every closed bounded set is compact.

The hypothesis $n \ge 1$ is kept from the statement formalized here; the conclusion holds without
it (`properSpace_convexBody`).

Source: derived here. -/
theorem isCompact_of_isClosed_of_isBounded (n : ℕ) (_hn : 1 ≤ n)
    {S : Set (ConvexBody (EuclideanSpace ℝ (Fin n)))} (hS : IsClosed S)
    (hSb : Bornology.IsBounded S) : IsCompact S :=
  isCompact_of_isClosed_isBounded hS hSb

end MathlibExt.Geometry.Convex.BlaschkeSelection
