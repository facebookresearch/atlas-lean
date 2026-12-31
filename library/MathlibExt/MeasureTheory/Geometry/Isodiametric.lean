/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The isodiametric inequality in Euclidean space

No subset of `ℝⁿ` has larger volume than a ball of the same diameter: for every set
`s ⊆ EuclideanSpace ℝ (Fin n)`,
```
volume s ≤ (ω_n / 2 ^ n) * ediam s ^ n,
```
where `ω_n = volume (ball 0 1)` is the volume of the unit ball. No measurability, compactness or
convexity of `s` is assumed (the left-hand side is the outer Lebesgue measure).

The proof follows the classical argument by Steiner symmetrisation in the coordinate
directions. As a proof device we use, for a coordinate `i`, the set obtained from `K` by
replacing its intersection with each line parallel to the `i`-th axis, read as a subset `F` of
`ℝ`, by the half-difference set `(F - F) / 2`. When these fibres are closed intervals, as for a
compact convex `K`, this is Steiner symmetrisation: `[a, b]` becomes the centred interval of the
same length, so by Fubini the volume is unchanged (for other sets it may differ, e.g.
`[0, 1] ∪ [2, 3]` becomes `[-3/2, 3/2]`). The construction never increases distances and keeps
compact convex sets compact and convex. After it has been applied along all `n` axes the set is
symmetric under `x ↦ -x`, so if its points are pairwise at distance at most `D` it lies in the
closed ball of radius `D / 2` about the origin. A set whose points are pairwise at distance at
most a finite `D` is first replaced by its closed convex hull, which is then bounded, hence
compact, convex and satisfies the same distance bound. In `isodiametric_inequality` a set of
infinite diameter is handled separately: in positive dimension the right-hand side is `⊤`, and in
dimension `0` the unit ball is the whole space.

## Main declarations

* `MathlibExt.EuclideanSpace.volume_le_of_dist_le`: a set whose points are pairwise at distance at
  most `D` has volume at most `ENNReal.ofReal ((D / 2) ^ n) * ω_n`; for `D ≥ 0` this is the volume
  of a closed ball of radius `D / 2`, and for `D < 0` the set is empty.
* `MathlibExt.EuclideanSpace.isodiametric_inequality`: the same bound in terms of the extended
  diameter, `volume s ≤ ω_n / 2 ^ n * ediam s ^ n`, valid in every dimension including `0`.
* `MathlibExt.InnerProductSpace.isodiametric_inequality`: the same inequality in any
  finite-dimensional real inner product space, with the volume of its own unit ball.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, Section 2.2 (isodiametric inequality, proved by Steiner symmetrisation).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal Pointwise

namespace MathlibExt.EuclideanSpace

variable {d : ℕ}

/-! ### Coordinate reflections -/

/-- Change the sign of the coordinates indexed by `s`, as a linear isometry. -/
private def signFlip (s : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  .piLpCongrRight 2 fun j => if j ∈ s then .neg ℝ else .refl ℝ ℝ

/-- Coordinate `j` of `signFlip s v` is `-v j` when `j ∈ s` and `v j` otherwise. -/
private theorem signFlip_apply (s : Finset (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    signFlip s v j = if j ∈ s then -v j else v j := by
  by_cases hj : j ∈ s <;> simp [signFlip, hj]

/-! ### Symmetrisation along one axis -/

/-- Half-difference symmetrisation along the `i`-th coordinate axis: the midpoints of `a` and the
reflection of `b` in the `i`-th coordinate, for `a, b ∈ K` with equal coordinates off the `i`-th
one. Such a midpoint `p` has `pᵢ = (aᵢ - bᵢ) / 2` and `pⱼ = aⱼ` for `j ≠ i`. Each line parallel to
the axis meets the result in `(F - F) / 2`, where `F` is the fibre of `K` on that line; this is
Steiner symmetrisation when the fibres are closed intervals. -/
private def halfDiffSymm (i : Fin d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∃ a ∈ K, ∃ b ∈ K, (∀ j, j ≠ i → a j = b j) ∧ p = (1 / 2 : ℝ) • (a + signFlip {i} b)}

/-- Half-difference symmetrisation along an axis does not increase distances: if all points of
`K` are pairwise at distance at most `D`, so are all points of `halfDiffSymm i K`. -/
private theorem dist_le_of_mem_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hK : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ halfDiffSymm i K) (hq : q ∈ halfDiffSymm i K) : dist p q ≤ D := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hp
  obtain ⟨c, hc, e, he, -, rfl⟩ := hq
  have h := dist_add_add_le a (signFlip {i} b) c (signFlip {i} e)
  rw [LinearIsometryEquiv.dist_map] at h
  rw [dist_smul₀, Real.norm_of_nonneg (by norm_num)]
  linarith [hK a ha c hc, hK b hb e he]

/-- If `K` is stable under changing the signs of the coordinates in `s`, and `i ∉ s`, then
`halfDiffSymm i K` is stable under changing the signs of the coordinates in `insert i s`. -/
private theorem signFlip_insert_mem_halfDiffSymm {i : Fin d} {s : Finset (Fin d)} (hi : i ∉ s)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ q ∈ K, signFlip s q ∈ K)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ halfDiffSymm i K) :
    signFlip (insert i s) p ∈ halfDiffSymm i K := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hp
  refine ⟨signFlip s b, hK b hb, signFlip s a, hK a ha, fun j hj => ?_, ?_⟩
  · simp [signFlip_apply, hab j hj]
  · ext j
    by_cases hj : j = i
    · subst hj; simp [signFlip_apply, hi]; ring
    · simp [signFlip_apply, hj, hab j hj]

/-- Half-difference symmetrisation along an axis maps compact sets to compact sets. -/
private theorem isCompact_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) : IsCompact (halfDiffSymm i K) := by
  have hline : IsClosed {ab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ∀ j, j ≠ i → ab.1 j = ab.2 j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  convert ((hK.prod hK).inter_right hline).image
    (f := fun ab => (1 / 2 : ℝ) • (ab.1 + signFlip {i} ab.2)) (by fun_prop) using 1
  ext p
  simp [halfDiffSymm, and_assoc, eq_comm]

/-- Half-difference symmetrisation along an axis maps convex sets to convex sets. -/
private theorem convex_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) : Convex ℝ (halfDiffSymm i K) := by
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩ _ ⟨c, hc, e, he, hce, rfl⟩ s t hs ht hst
  refine ⟨s • a + t • c, hK ha hc hs ht hst, s • b + t • e, hK hb he hs ht hst, fun j hj => ?_, ?_⟩
  · simp [hab j hj, hce j hj]
  · simp only [map_add, map_smul]
    module

/-! ### Fibres and volume -/

/-- The fibre of `K` along the `i`-th axis above the remaining coordinates `y`. -/
private def axisFiber {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin (n + 1))
    (y : Fin n → ℝ) : Set ℝ :=
  {x | (WithLp.toLp 2 (i.insertNth x y) : EuclideanSpace ℝ (Fin (n + 1))) ∈ K}

private theorem axisFiber_halfDiffSymm {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    axisFiber (halfDiffSymm i K) i y = (1 / 2 : ℝ) • (axisFiber K i y - axisFiber K i y) := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, hab, heq⟩
    have hcoord (j : Fin (n + 1)) := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) heq
    have hy : y = i.removeNth (WithLp.ofLp a) := by
      funext k
      have := hcoord (i.succAbove k)
      simp [signFlip_apply, ← hab _ (Fin.succAbove_ne i k)] at this
      simp only [Fin.removeNth]
      linarith
    have hyb : y = i.removeNth (WithLp.ofLp b) :=
      hy.trans (funext fun k => hab _ (Fin.succAbove_ne i k))
    refine ⟨a i - b i, ⟨a i, ?_, b i, ?_, rfl⟩, ?_⟩
    · simpa only [axisFiber, Set.mem_ofPred_eq, hy, Fin.insertNth_self_removeNth] using ha
    · simpa only [axisFiber, Set.mem_ofPred_eq, hyb, Fin.insertNth_self_removeNth] using hb
    · simpa [signFlip_apply, sub_eq_add_neg, mul_add] using (hcoord i).symm
  · rintro ⟨z, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨_, hu, _, hv, (Fin.forall_iff_succAbove i).mpr ⟨by simp, by simp⟩, ?_⟩
    ext j
    cases j using i.succAboveCases <;> simp [signFlip_apply] <;> ring

private theorem convex_axisFiber {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : Convex ℝ K) (i : Fin (n + 1)) (y : Fin n → ℝ) : Convex ℝ (axisFiber K i y) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  change WithLp.toLp 2 _ ∈ K
  convert hK hx₁ hx₂ ha hb hab using 1
  ext j
  cases j using i.succAboveCases <;> simp [← add_mul, hab]

/-- A compact convex subset of `ℝ` has the same length as its half-difference set. -/
private theorem volume_half_sub_self {A : Set ℝ} (hA : IsCompact A) (hA' : Convex ℝ A) :
    volume ((1 / 2 : ℝ) • (A - A)) = volume A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have horder : sInf A ≤ sSup A := csInf_le hA.bddBelow (hA.sSup_mem hne)
  rw [eq_Icc_of_connected_compact (hA'.isConnected hne) hA, Set.Icc_sub_Icc horder horder,
    Measure.addHaar_smul_of_nonneg _ (by norm_num), Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp
  ring

/-- Separating the `i`-th coordinate from the others, as a measurable equivalence. -/
private def axisCoordinates {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private theorem measurePreserving_axisCoordinates {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (axisCoordinates i) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

/-- Fubini along the `i`-th axis: the volume of a measurable set is the integral of the lengths of
its fibres. -/
private theorem volume_eq_lintegral_axisFiber {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hK : MeasurableSet K) (i : Fin (n + 1)) :
    volume K = ∫⁻ y : Fin n → ℝ, volume (axisFiber K i y) := by
  rw [← ((measurePreserving_axisCoordinates i).symm _).measure_preimage_equiv K]
  exact Measure.prod_apply_symm ((axisCoordinates i).symm.measurable hK)

/-- Half-difference symmetrisation along an axis preserves the volume of a compact convex
set. -/
private theorem volume_halfDiffSymm (i : Fin d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hK' : Convex ℝ K) : volume (halfDiffSymm i K) = volume K := by
  obtain _ | n := d
  · exact i.elim0
  rw [volume_eq_lintegral_axisFiber (isCompact_halfDiffSymm i hK).isClosed.measurableSet i,
    volume_eq_lintegral_axisFiber hK.isClosed.measurableSet i]
  refine lintegral_congr fun y => ?_
  rw [axisFiber_halfDiffSymm]
  have hi : Isometry (fun x : ℝ => (i.insertNth x y : Fin (n + 1) → ℝ)) :=
    Isometry.of_dist_eq fun x z => by simp
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.toHomeomorph
  have hcompact : IsCompact (axisFiber K i y) :=
    hi.isClosedEmbedding.isCompact_preimage (e.isClosedEmbedding.isCompact_preimage hK)
  exact volume_half_sub_self hcompact (convex_axisFiber hK' i y)

/-! ### Symmetrisation along every axis -/

/-- For a compact convex set `K` whose points are pairwise at distance at most `D` and a finite set
`s` of coordinates, there is a compact convex set `L` with the same volume as `K` whose points are
pairwise at distance at most `D` and which is stable under changing the signs of the coordinates in
`s`. It is obtained from `K` by symmetrising along the axes in `s`, one after the other. -/
private theorem exists_signFlip_stable {K : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hK : IsCompact K) (hK' : Convex ℝ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (s : Finset (Fin d)) :
    ∃ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L ∧ Convex ℝ L ∧ volume L = volume K ∧
      (∀ x ∈ L, ∀ y ∈ L, dist x y ≤ D) ∧ ∀ p ∈ L, signFlip s p ∈ L := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨K, hK, hK', rfl, hD, fun p hp => ?_⟩
    rwa [show signFlip ∅ p = p by ext j; simp [signFlip_apply]]
  | insert i s hi ih =>
    obtain ⟨L, hL, hL', hvol, hdist, hflip⟩ := ih
    exact ⟨halfDiffSymm i L, isCompact_halfDiffSymm i hL, convex_halfDiffSymm i hL',
      (volume_halfDiffSymm i hL hL').trans hvol,
      fun x hx y hy => dist_le_of_mem_halfDiffSymm i hdist hx hy,
      fun p hp => signFlip_insert_mem_halfDiffSymm hi hflip hp⟩

/-! ### The isodiametric inequality -/

/-- **Isodiametric inequality for a distance bound.** If all points of a set `s ⊆ ℝᵈ` are
pairwise at distance at most `D`, then the (outer) volume of `s` is at most
`ENNReal.ofReal ((D / 2) ^ d)` times the volume of the unit ball. If `D < 0`, then `s` is empty
(each of its points is at distance `0` from itself), so the bound holds trivially; for `D ≥ 0` it
is the volume of a closed ball of radius `D / 2`. -/
theorem volume_le_of_dist_le (s : Set (EuclideanSpace ℝ (Fin d))) {D : ℝ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    volume s ≤ ENNReal.ofReal ((D / 2) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hD : 0 ≤ D := by simpa using hs x hx x hx
  have hb : Bornology.IsBounded s := Metric.isBounded_iff.mpr ⟨D, fun x hx y hy => hs x hx y hy⟩
  have hc : IsCompact (closedConvexHull ℝ s) := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact (isBounded_convexHull.mpr hb).isCompact_closure
  have hdist : ∀ x ∈ closedConvexHull ℝ s, ∀ y ∈ closedConvexHull ℝ s, dist x y ≤ D := by
    intro x hx y hy
    refine (Metric.dist_le_diam_of_mem hc.isBounded hx hy).trans ?_
    rw [closedConvexHull_eq_closure_convexHull, Metric.diam_closure, convexHull_diam]
    exact Metric.diam_le_of_forall_dist_le hD hs
  obtain ⟨L, -, -, hvol, hL, hflip⟩ :=
    exists_signFlip_stable hc convex_closedConvexHull hdist Finset.univ
  have hsub : L ⊆ closedBall 0 (D / 2) := by
    intro x hx
    have h := hL x hx _ (hflip x hx)
    rw [show signFlip Finset.univ x = -x by ext j; simp [signFlip_apply], dist_eq_norm,
      sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_two] at h
    rw [mem_closedBall, dist_zero_right]
    linarith
  calc volume s ≤ volume (closedConvexHull ℝ s) := measure_mono subset_closedConvexHull
    _ = volume L := hvol.symm
    _ ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (D / 2)) := measure_mono hsub
    _ = _ := by
        rw [Measure.addHaar_closedBall volume _ (by linarith), finrank_euclideanSpace_fin]

/-- **Isodiametric inequality.** For every set `s ⊆ ℝᵈ`, with no measurability or boundedness
assumption, the (outer) volume of `s` is at most `ω_d / 2 ^ d · (diam s) ^ d`, where `ω_d` is the
volume of the unit ball and `diam s` is the extended diameter of `s`. In words, a ball has the
largest volume among sets of a given diameter. In dimension `0` both sides equal `1` for a
nonempty set. -/
theorem isodiametric_inequality (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume s ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) / 2 ^ d * ediam s ^ d := by
  cases d with
  | zero =>
    rw [pow_zero, pow_zero, div_one, mul_one,
      Subsingleton.eq_univ_of_nonempty (Metric.nonempty_ball.mpr one_pos)]
    exact measure_mono (Set.subset_univ s)
  | succ n =>
    by_cases hinf : ediam s = ⊤
    · have hcoef : volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / 2 ^ (n + 1) ≠ 0 :=
        (ENNReal.div_pos (measure_ball_pos volume _ one_pos).ne' (by finiteness)).ne'
      simp [hinf, hcoef]
    · convert volume_le_of_dist_le s fun x hx y hy => dist_le_diam_of_mem' hinf hx hy using 1
      rw [div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_pow diam_nonneg, diam, ENNReal.ofReal_toReal hinf]
      simp only [div_eq_mul_inv]
      ring

end MathlibExt.EuclideanSpace

namespace MathlibExt.InnerProductSpace

/-- **Isodiametric inequality in an inner product space.** Let `V` be a real inner product space
of finite dimension `n`, with its Borel σ-algebra and Lebesgue measure `volume`. For every set
`s ⊆ V`, the (outer) volume of `s` is at most `ω / 2 ^ n · (diam s) ^ n`, where `ω` is the volume
of the unit ball of `V` and `diam s` is the extended diameter of `s`. -/
theorem isodiametric_inequality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : Set V) :
    volume s ≤ volume (ball (0 : V) 1) / 2 ^ Module.finrank ℝ V * ediam s ^ Module.finrank ℝ V := by
  set b := stdOrthonormalBasis ℝ V
  have hmp := b.measurePreserving_repr
  have hemb : MeasurableEmbedding b.repr := b.repr.toHomeomorph.measurableEmbedding
  have h1 : volume s = volume (b.repr '' s) := by
    rw [← hmp.measure_preimage_emb hemb, b.repr.injective.preimage_image]
  have h2 : volume (ball (0 : V) 1) =
      volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1) := by
    rw [← hmp.measure_preimage_emb hemb, b.repr.preimage_ball, map_zero]
  rw [h1, h2, ← b.repr.isometry.ediam_image s]
  exact EuclideanSpace.isodiametric_inequality _

end MathlibExt.InnerProductSpace
