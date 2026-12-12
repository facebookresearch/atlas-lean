/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.IlluminationInteriorEquivalence
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Abel

/-!
# Directional illumination and covering by smaller homothets

For a compact convex body with nonempty interior in positive-dimensional Euclidean space and
any finite count, directional illumination and covering by smaller positive homothets are
equivalent. The proof uses interior translates and chooses a common contraction by compactness.

## References

* Károly Bezdek and Muhammad A. Khan, *The Geometry of Homothetic Covering and Illumination*,
  in *Discrete Geometry and Symmetry*, Springer Proceedings in Mathematics & Statistics **234**
  (2018), pp. 1–30, §1. Preprint: https://arxiv.org/abs/1602.06040v2.
* Vladimir Boltyanski, Horst Martini, and Petru S. Soltan, *Excursions into Combinatorial Geometry*,
  Springer (1997), §34, cited by Bezdek and Khan for the covering and illumination equivalences.
* The antitone open-cover argument adapts the proof of
  `coveredByTranslates_of_illuminatedByDirections` in
  `MathlibExt.Geometry.Convex.IlluminationInteriorCovering`.
-/

namespace ConvexCovering

open Set

private theorem interiorTranslates_iff_smallerPositiveHomothets {n q : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    CoveredByInteriorTranslates K q ↔ CoveredBySmallerPositiveHomothets K q := by
  obtain ⟨hcompact, hconvex, c, hc⟩ := hK
  rw [coveredByInteriorTranslates_iff, coveredByTranslates_iff]
  constructor
  · rintro ⟨v, hv⟩
    -- The parameter is the reciprocal of the contraction ratio.
    let U (t : Ioi (1 : ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋃ i, (fun x ↦ c + t.val • (x - v i - c)) ⁻¹' interior K
    have hOpen (t) : IsOpen (U t) := isOpen_iUnion fun _ ↦
      isOpen_interior.preimage (by fun_prop)
    have hCover : K ⊆ ⋃ t, U t := by
      intro x hx
      obtain ⟨i, y, hy, rfl⟩ := hv x hx
      have hnear : IsOpen ((fun t : ℝ ↦ c + t • (v i + y - v i - c)) ⁻¹' interior K) :=
        isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hone : (1 : ℝ) ∈ (fun t : ℝ ↦ c + t • (v i + y - v i - c)) ⁻¹' interior K := by
        simpa [add_comm (v i) y] using hy
      have hclosure : (1 : ℝ) ∈ closure (Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
      obtain ⟨t, hty, ht⟩ := mem_closure_iff.mp hclosure _ hnear hone
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_iUnion.mpr ⟨i, hty⟩⟩
    -- For each translate the expanded point stays inside when the expansion is shortened.
    have hAnti : Antitone U := by
      intro s t hst x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have ht : 0 < t.val := zero_lt_one.trans t.property
      have hs : 0 < s.val := zero_lt_one.trans s.property
      have hratio : s.val / t.val ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hs ht, (div_le_one ht).mpr hst⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      simpa only [mem_preimage, smul_smul, div_mul_cancel₀ _ ht.ne'] using
        hconvex.add_smul_mem_interior (interior_subset hc) (mem_preimage.mp hi) hratio
    obtain ⟨t, ht⟩ := hcompact.elim_directed_cover U hOpen hCover (fun s t ↦
      ⟨min s t, hAnti (min_le_left _ _), hAnti (min_le_right _ _)⟩)
    have htpos := zero_lt_one.trans t.property
    refine ⟨fun _ ↦ t.val⁻¹, fun i ↦ v i + (c - t.val⁻¹ • c),
      fun _ ↦ ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ t.property⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
    refine ⟨i, c + t.val • (x - v i - c), interior_subset hi, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    abel
  · rintro ⟨r, v, hr, hv⟩
    refine ⟨fun i ↦ v i - (1 - r i) • c, fun x hx ↦ ?_⟩
    obtain ⟨i, y, hy, rfl⟩ := hv x hx
    have hsum : 1 - r i + r i = 1 := sub_add_cancel _ _
    refine ⟨i, (1 - r i) • c + r i • y,
      hconvex.combo_interior_self_mem_interior hc hy (sub_pos.mpr (hr i).2) (hr i).1.le hsum, ?_⟩
    change v i - (1 - r i) • c + ((1 - r i) • c + r i • y) = v i + r i • y
    rw [← add_assoc, sub_add_cancel]

/-- **Directional illumination is equivalent to covering by smaller homothets.** Let $n \ge 1$,
let $K \subseteq \mathbb{R}^n$ be a convex body and let $q$ be a natural number. Then some $q$
unit vectors illuminate $K$ if and only if $K$ is covered by $q$ homothets
$v_1 + r_1 K, \dots, v_q + r_q K$ with $v_i \in \mathbb{R}^n$ and $0 < r_i < 1$, repetitions
allowed.

Source: Bezdek and Khan, arXiv:1602.06040v2, introduction. -/
public theorem directionalHomothetFormulationsEquivalent :
    ∀ n : ℕ, 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
      ∀ q : ℕ, IlluminatedByDirections K q ↔ CoveredBySmallerPositiveHomothets K q := by
  intro n hn K hK q
  exact (directionalInteriorFormulationsEquivalent n hn K hK q).trans
    (interiorTranslates_iff_smallerPositiveHomothets hK)

end ConvexCovering
