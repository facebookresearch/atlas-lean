/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
import Mathlib.NumberTheory.PythagoreanTriples

/-!
# Unit-distance pairs from two orthogonal circles

Placing points on the two circles of radius `√(1/2)` centred at the origin in the
orthogonal planes spanned by the first two and the last two coordinates of `ℝ⁴`
gives distance `1` between every pair of points on different circles. Counting both
orientations of these pairs gives the lower bound for the number of unordered unit distances.

## Main results

* `MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted.orthogonal_circles_unit_distances`:
  for every natural number `n ≥ 1`, an `n`-point set in `EuclideanSpace ℝ (Fin 4)`
  with at least `(n / 2) * ((n + 1) / 2)` unordered unit distances exists.

## References

K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput.
Geom. 41 (2009), 1-27, Section 1, https://doi.org/10.1007/s00454-008-9082-x. Section 1 of
the author's manuscript, https://arxiv.org/abs/0707.0213, credits the orthogonal-circle
construction to Lenz.
-/

@[expose] public section

namespace MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted

private noncomputable def circlePoint (t : ℝ) : ℝ × ℝ :=
  circleEquivGen (fun x : ℝ ↦ by positivity) t

private lemma circlePoint_sq (t : ℝ) : (circlePoint t).1 ^ 2 + (circlePoint t).2 ^ 2 = 1 :=
  (circleEquivGen (fun x : ℝ ↦ by positivity) t).property.1

private lemma circlePoint_injective : Function.Injective circlePoint := by
  intro s t h
  exact (circleEquivGen (fun x : ℝ ↦ by positivity)).injective (Subtype.ext h)

private noncomputable def leftPoint (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.sqrt (1 / 2) * (circlePoint t).1,
    Real.sqrt (1 / 2) * (circlePoint t).2, 0, 0]

private noncomputable def rightPoint (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, Real.sqrt (1 / 2) * (circlePoint t).1,
    Real.sqrt (1 / 2) * (circlePoint t).2]

private lemma leftPoint_injective : Function.Injective leftPoint := by
  intro s t h
  apply circlePoint_injective
  have hr : Real.sqrt (1 / 2) ≠ 0 := by positivity
  apply Prod.ext
  · exact mul_left_cancel₀ hr (by simpa [leftPoint] using congrArg (fun p ↦ p 0) h)
  · exact mul_left_cancel₀ hr (by simpa [leftPoint] using congrArg (fun p ↦ p 1) h)

private lemma rightPoint_injective : Function.Injective rightPoint := by
  intro s t h
  apply circlePoint_injective
  have hr : Real.sqrt (1 / 2) ≠ 0 := by positivity
  apply Prod.ext
  · exact mul_left_cancel₀ hr (by simpa [rightPoint] using congrArg (fun p ↦ p 2) h)
  · exact mul_left_cancel₀ hr (by simpa [rightPoint] using congrArg (fun p ↦ p 3) h)

private lemma cross_dist (s t : ℝ) : dist (leftPoint s) (rightPoint t) = 1 := by
  have hs := circlePoint_sq s
  have ht := circlePoint_sq t
  have hd : dist (leftPoint s) (rightPoint t) ^ 2 = 1 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Real.dist_eq, sq_abs]
    simp [leftPoint, rightPoint, mul_pow]
    nlinarith only [hs, ht]
  nlinarith [dist_nonneg (x := leftPoint s) (y := rightPoint t)]

/-- **Unit-distance pairs from two orthogonal circles.** For every natural number $n \ge 1$ there
is a set $P$ of exactly $n$ points in $\mathbb{R}^4$ with at least $\lfloor n/2 \rfloor \lceil n/2
\rceil$ unordered pairs of points of $P$ at distance exactly $1$, equivalently at least
$2\lfloor n/2 \rfloor \lceil n/2 \rceil$ ordered pairs.

Source: K. J. Swanepoel, *Unit distances and diameters in Euclidean spaces*, Discrete Comput.
Geom. 41 (2009), 1-27, Section 1, https://doi.org/10.1007/s00454-008-9082-x; author's manuscript,
Section 1, https://arxiv.org/abs/0707.0213, which credits the orthogonal-circle construction to
Lenz. -/
public theorem orthogonal_circles_unit_distances :
    ∀ n : ℕ, 1 ≤ n →
      ∃ P : Finset (EuclideanSpace ℝ (Fin 4)),
        P.card = n ∧ (n / 2) * ((n + 1) / 2) ≤ unitDistNum P := by
  classical
  intro n _
  let A := (Finset.range (n / 2)).image (fun k : ℕ ↦ leftPoint (k : ℝ))
  let B := (Finset.range ((n + 1) / 2)).image (fun k : ℕ ↦ rightPoint (k : ℝ))
  have ha : A.card = n / 2 := by
    exact (Finset.card_image_of_injective _
      (leftPoint_injective.comp Nat.cast_injective)).trans (Finset.card_range _)
  have hb : B.card = (n + 1) / 2 := by
    exact (Finset.card_image_of_injective _
      (rightPoint_injective.comp Nat.cast_injective)).trans (Finset.card_range _)
  have hne (s t : ℝ) : leftPoint s ≠ rightPoint t := by
    intro h
    have hd := cross_dist s t
    rw [h, dist_self] at hd
    norm_num at hd
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hp
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hq
    exact hne s t (hs.trans ht.symm)
  have hd (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ A)
      (q : EuclideanSpace ℝ (Fin 4)) (hq : q ∈ B) : dist p q = 1 := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
    exact cross_dist s t
  let P := A ∪ B
  refine ⟨P, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hab, ha, hb]
    omega
  · have hprod : Disjoint (A ×ˢ B) (B ×ˢ A) := by
      apply Finset.disjoint_left.mpr
      intro pq hp hq
      exact Finset.disjoint_left.mp hab (Finset.mem_product.mp hp).1
        (Finset.mem_product.mp hq).1
    have hc : ((A ×ˢ B) ∪ (B ×ˢ A)).card = 2 * (n / 2 * ((n + 1) / 2)) := by
      rw [Finset.card_union_of_disjoint hprod, Finset.card_product, Finset.card_product,
        ha, hb]
      ring
    have hsubset : (A ×ˢ B) ∪ (B ×ˢ A) ⊆
        P.offDiag.filter (fun pair ↦ dist pair.1 pair.2 = 1) := by
      intro pq hpq
      rcases Finset.mem_union.mp hpq with hpq | hpq
      · obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
        refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_union_left B hp, Finset.mem_union_right A hq, ?_⟩, hd _ hp _ hq⟩
        intro h
        exact Finset.disjoint_left.mp hab hp (h ▸ hq)
      · obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
        refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_union_right A hp, Finset.mem_union_left B hq, ?_⟩, ?_⟩
        · intro h
          exact Finset.disjoint_left.mp hab hq (h ▸ hp)
        · rw [dist_comm]
          exact hd _ hq _ hp
    have hcount := Nat.div_le_div_right (c := 2) (Finset.card_le_card hsubset)
    rw [hc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hcount
    exact hcount

end MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted
