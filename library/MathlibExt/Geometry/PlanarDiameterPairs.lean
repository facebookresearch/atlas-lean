/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DiameterPairsCountErdosProblem223HighDimDiameterPairsAsymptoticHolds
import MathlibExt.Geometry.ExtremeDistancesProduct
import MathlibExt.Geometry.OrderedUnorderedUnitDistances
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Diameter pairs in the plane

For the upper bound, use the endpoint count from `ExtremeDistancesProduct`. To attain it,
take the origin and points on a unit circle arc whose endpoints are one unit apart. The
bounding rectangle of the arc has diagonal one, so all the chords have length at most one.

Statement credit: UnsolvedMath (ulamai/UnsolvedMath v1.8.0, CC BY 4.0), record `UM-30006775`
(`EP-223`) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted

/-- **Erdős problem 223 in the plane: $n$ diameter pairs.** For every $n \ge 3$, the maximum
number of unordered pairs at distance $1$ among $n$ points of $\mathbb{R}^2$ of diameter $1$
is $n$. This asserts both an upper bound for every such set and the existence of one attaining it.
See [the planar theorem](planar-diameter-pairs-max-holds.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #223, https://www.erdosproblems.com/223
  (not read; unverified).
- [K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput. Geom.
  41 (2009), 1–27 (§1.2)][swanepoel2009diameters] (not read; unverified).
- H. Hopf and E. Pannwitz (1934), attribution for the plane in Erdős Problems, Problem #223
  (not read; unverified). -/
def planarDiameterPairsMax : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = 1 → unitPairCount A ≤ 2 * n) ∧
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧ unitPairCount A = 2 * n

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

open ExtremeDistancesProductErdosProblem957Wanted OrderedUnorderedUnitDistances in
private lemma planar_upper_bound (A : Finset Plane) (hA : Metric.diam (A : Set Plane) = 1) :
    unitPairCount A ≤ 2 * A.card := by
  classical
  have hD (x) (hx : x ∈ A) (y) (hy : y ∈ A) : dist x y ≤ 1 :=
    (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy).trans_eq hA
  have hsub : A.offDiag ⊆ A.product A := by
    intro p hp
    obtain ⟨hx, hy, -⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨hx, hy⟩
  calc
    unitPairCount A ≤ ((A.product A).filter fun p => dist p.1 p.2 = 1).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ = 2 * unitDistNum A := ordered_unit_distance_count A
    _ ≤ 2 * A.card := Nat.mul_le_mul_left 2 ((diameter_count hD).trans (Finset.card_filter_le ..))

private noncomputable def arcPoint (t : ℝ) : Plane := !₂[t, √(1 - t ^ 2)]

private lemma norm_arcPoint {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : ‖arcPoint t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change t ^ 2 + √(1 - t ^ 2) ^ 2 = 1 ^ 2
  rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
  ring

private lemma chord_sq (s t : ℝ) : dist (arcPoint s) (arcPoint t) ^ 2 =
    (s - t) ^ 2 + (√(1 - s ^ 2) - √(1 - t ^ 2)) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma chord_le_one {s t : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : dist (arcPoint s) (arcPoint t) ≤ 1 := by
  have height (x : ℝ) (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) : √(1 - x ^ 2) ≤ √(3 / 4) :=
    Real.sqrt_le_sqrt (by nlinarith [hx.1])
  have hw : (s - t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [hs.1, ht.2]) (by linarith [ht.1, hs.2])
  have hh : (√(1 - s ^ 2) - √(1 - t ^ 2)) ^ 2 ≤ √(3 / 4 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [height t ht, Real.sqrt_nonneg (1 - s ^ 2)])
      (by linarith [height s hs, Real.sqrt_nonneg (1 - t ^ 2)])
  apply (sq_le_sq₀ dist_nonneg zero_le_one).mp
  rw [chord_sq]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]

/-- Adjoining the centre contributes both orientations of every radius, besides the two
orientations of the chord from `a` to `b`. -/
private lemma count_radii_and_chord {S : Finset Plane} (hS : ∀ x ∈ S, ‖x‖ = 1)
    {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : dist a b = 1) :
    2 * (S.card + 1) ≤ unitPairCount (insert 0 S) := by
  classical
  have hz : 0 ∉ S := by intro h; simpa using hS 0 h
  have hne : a ≠ b := by rintro rfl; simp at hab
  let E := S.offDiag.filter fun p => dist p.1 p.2 = 1
  have he : 1 < E.card := by
    refine Finset.one_lt_card.mpr ⟨(a, b), ?_, (b, a), ?_, fun h => hne (Prod.mk.inj h).1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩,
        (dist_comm ..).trans hab⟩
  have left : ({0} ×ˢ S).filter (fun p => dist p.1 p.2 = 1) = {0} ×ˢ S := by
    simpa [Finset.filter_eq_self] using hS
  have right : (S ×ˢ {0}).filter (fun p => dist p.1 p.2 = 1) = S ×ˢ {0} := by
    simpa [Finset.filter_eq_self] using hS
  have hd₁ : Disjoint E ({0} ×ˢ S) := by
    rw [Finset.disjoint_left]
    simp only [E, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product, Finset.mem_singleton]
    grind
  have hd₂ : Disjoint (E ∪ {0} ×ˢ S) (S ×ˢ {0}) := by
    rw [Finset.disjoint_left]
    simp only [E, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product,
      Finset.mem_singleton]
    grind
  rw [unitPairCount, Finset.offDiag_insert hz, Finset.filter_union, Finset.filter_union, left,
    right, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
    Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul, mul_one]
  change _ ≤ E.card + S.card + S.card
  omega

/-- **Erdős problem 223 in the plane.** For every $n \ge 3$, a set of $n$ points of diameter $1$
in $\mathbb{R}^2$ has at most $n$ unordered pairs at distance $1$, and some such set attains
this bound. This proves [the planar maximum](planar-diameter-pairs-max.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #223, https://www.erdosproblems.com/223
  (not read; unverified).
- [K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput. Geom.
  41 (2009), 1–27 (§1.2)][swanepoel2009diameters] (not read; unverified).
- H. Hopf and E. Pannwitz (1934), attribution for the plane in Erdős Problems, Problem #223
  (not read; unverified). -/
public theorem planarDiameterPairsMax_holds : planarDiameterPairsMax := by
  classical
  intro n hn
  refine ⟨fun A hcard hA => hcard ▸ planar_upper_bound A hA, ?_⟩
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  have hsub : ({1 / 2, 1} : Set ℝ) ⊆ Set.Icc (1 / 2) 1 := by
    rintro x (rfl | hx)
    · exact Set.left_mem_Icc.mpr hlt.le
    · rw [Set.mem_singleton_iff.mp hx]
      exact Set.right_mem_Icc.mpr hlt.le
  obtain ⟨T, hfin, hends, hT, hcard⟩ := (Set.Icc_infinite hlt).exists_superset_ncard_eq hsub
    (Set.finite_singleton _ |>.insert _) (k := n - 1) (by rw [Set.ncard_pair hlt.ne]; omega)
  lift T to Finset ℝ using hfin
  simp only [Set.ncard_coe_finset] at hcard
  let S := T.image arcPoint
  have hinj : Function.Injective arcPoint := fun _ _ h => congrArg (fun p : Plane => p 0) h
  have hsize : S.card = n - 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hS : ∀ x ∈ S, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact norm_arcPoint (hT ht)
  have hz : 0 ∉ S := by intro h; simpa using hS 0 h
  have ha : arcPoint (1 / 2) ∈ S := Finset.mem_image_of_mem _ (hends (by simp))
  have hb : arcPoint 1 ∈ S := Finset.mem_image_of_mem _ (hends (by simp))
  have hab : dist (arcPoint (1 / 2)) (arcPoint 1) = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [chord_sq, one_pow, sub_self, Real.sqrt_zero, sub_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc : (insert 0 S).card = n := by rw [Finset.card_insert_of_notMem hz]; omega
  have hd : Metric.diam (↑(insert 0 S) : Set Plane) = 1 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le zero_le_one
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · simp [hS y hy]
      · simp [hS x hx]
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        exact chord_le_one (hT hs) (hT ht)
    · rw [← hab]
      exact Metric.dist_le_diam_of_mem (insert 0 S).finite_toSet.isBounded
        (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
  refine ⟨insert 0 S, hc, hd, le_antisymm ((planar_upper_bound _ hd).trans_eq (by rw [hc])) ?_⟩
  have h := count_radii_and_chord hS ha hb hab
  omega

end MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted
