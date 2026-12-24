/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import MathlibExt.Topology.Sphere.StandardCover
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The pointed disk-boundary quotient in all dimensions

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, p. 8, and §2.2, proof of Lemma 2.34(a), p. 137.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Topology Set Metric

namespace AlgebraicTopology.PointedDiskQuotient

private abbrev pt := TopCat.of PUnit.{1}
private abbrev toPt (X : TopCat.{0}) : X ⟶ pt := TopCat.isTerminalPUnit.from X
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev spherePt (d : ℕ) : pt ⟶ TopCat.sphere.{0} d := TopCat.const (ULift.up (northPt d))

private lemma collapseSquare {B D Y : TopCat.{0}} (i : B ⟶ D) (q : D ⟶ Y) (b : B)
    (y : pt ⟶ Y) (hq : IsQuotientMap q) (hc : toPt B ≫ y = i ≫ q)
    (hf : ∀ x z, q x = q z → x = z ∨ ∃ a b : B, i a = x ∧ i b = z) :
    IsPushout (toPt B) i y q := by
  apply IsPushout.of_isColimit (c := PushoutCocone.mk y q hc)
  apply PushoutCocone.isColimitAux'
  intro s
  have fac : Function.FactorsThrough s.inr q := by
    intro x z h
    rcases hf x z h with rfl | ⟨u, v, rfl, rfl⟩
    · rfl
    · exact (ConcreteCategory.congr_hom s.condition u).symm.trans
        (ConcreteCategory.congr_hom s.condition v)
  let f := TopCat.ofHom (hq.lift s.inr.hom fac)
  have hr : q ≫ f = s.inr := TopCat.hom_ext (hq.lift_comp _ _)
  refine ⟨f, ?_, hr, ?_⟩
  · ext x
    have e : toPt B ≫ y ≫ f = toPt B ≫ s.inl := by rw [← Category.assoc, hc, Category.assoc, hr,
      s.condition]
    exact ConcreteCategory.congr_hom e b
  · intro g _ hg; ext z; obtain ⟨x, rfl⟩ := hq.surjective z
    exact ConcreteCategory.congr_hom (hg.trans hr.symm) x

private def diskSphere (d : ℕ) [NeZero d] :
    Quotient (diskBoundarySetoid (E d)) ≃ₜ TopCat.sphere.{0} d :=
  (diskBoundaryQuotientSphere (E d) (by simp [E]) (northPt d)).trans Homeomorph.ulift.symm

private def diskMap (d : ℕ) [NeZero d] : TopCat.disk.{0} d ⟶ TopCat.sphere.{0} d :=
  TopCat.ofHom ⟨fun x => diskSphere d (Quotient.mk _ x.down),
    (diskSphere d).continuous.comp (continuous_quotient_mk'.comp Homeomorph.ulift.continuous)⟩

private lemma positiveDisk (d : ℕ) [NeZero d] :
    IsPushout (toPt (TopCat.diskBoundary d)) (TopCat.diskBoundaryInclusion d)
      (spherePt d) (diskMap d) := by
  let i := TopCat.diskBoundaryInclusion.{0} d
  let pole := northPt d
  let hq := ((diskSphere d).isQuotientMap.comp isQuotientMap_quotient_mk').comp
    (Homeomorph.ulift (X := closedBall (0 : E d) 1)).isQuotientMap
  obtain ⟨v, hv⟩ := exists_norm_eq (E d) (zero_le_one : (0 : ℝ) ≤ 1)
  let b : TopCat.diskBoundary.{0} d := .up ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  refine collapseSquare i (diskMap d) b (spherePt d) hq ?_ ?_
  · ext w
    apply ULift.ext
    exact ((diskBoundaryQuotientSphere_eq_pole_iff (E d) (by simp [E]) pole (i w).down).2
      (mem_sphere_zero_iff_norm.mp w.down.property)).symm
  · intro x z e
    have he := Quotient.exact ((diskSphere d).injective e)
    rcases he with h | ⟨hx, hz⟩
    · exact Or.inl (ULift.ext h)
    · exact Or.inr ⟨.up ⟨_, mem_sphere_zero_iff_norm.mpr hx⟩,
        .up ⟨_, mem_sphere_zero_iff_norm.mpr hz⟩, rfl, rfl⟩

private def zeroDiskMap : TopCat.disk.{0} 0 ⟶ TopCat.sphere.{0} 0 :=
  TopCat.const (ULift.up (southPt 0))

private lemma zeroDisk : IsPushout (toPt (TopCat.diskBoundary 0)) (TopCat.diskBoundaryInclusion 0)
    (spherePt 0) zeroDiskMap := by
  let j := TopCat.diskBoundaryInclusion.{0} 0
  let d : TopCat.disk.{0} 0 := .up ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩
  have hb (w : TopCat.diskBoundary.{0} 0) : False := by
    have hw := mem_sphere_zero_iff_norm.mp w.down.property
    rw [Subsingleton.elim w.down.val 0, norm_zero] at hw
    exact zero_ne_one hw
  have eq (x : TopCat.disk.{0} 0) : x = d := ULift.ext (Subtype.ext (Subsingleton.elim ..))
  have hc : toPt _ ≫ spherePt 0 = j ≫ zeroDiskMap := by ext w; exact (hb w).elim
  apply IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hc)
  apply PushoutCocone.isColimitAux'; intro s
  let f : TopCat.sphere.{0} 0 ⟶ s.pt := TopCat.ofHom
    ⟨fun (z : TopCat.sphere.{0} 0) => if sphereZeroHomeoBool z then s.inl PUnit.unit else s.inr d,
      continuous_of_discreteTopology (α := TopCat.sphere.{0} 0)⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · ext x; cases x
    change (if sphereZeroHomeoBool.{0} (.up (northPt 0)) then _ else _) = _
    rw [sphereZeroHomeoBool_northPt]; rfl
  · ext x; rw [eq x]
    change (if sphereZeroHomeoBool.{0} (.up (southPt 0)) then _ else _) = _
    rw [sphereZeroHomeoBool_southPt]; rfl
  · intro g hl hr; ext z
    cases h : sphereZeroHomeoBool z with
    | false =>
      have e := sphereZeroHomeoBool.injective (h.trans sphereZeroHomeoBool_southPt.symm)
      subst z
      refine (ConcreteCategory.congr_hom hr d).trans ?_
      change _ = if sphereZeroHomeoBool.{0} (.up (southPt 0)) then _ else _
      rw [sphereZeroHomeoBool_southPt]; rfl
    | true =>
      have e := sphereZeroHomeoBool.injective (h.trans sphereZeroHomeoBool_northPt.symm)
      subst z
      refine (ConcreteCategory.congr_hom hl PUnit.unit).trans ?_
      change _ = if sphereZeroHomeoBool.{0} (.up (northPt 0)) then _ else _
      rw [sphereZeroHomeoBool_northPt]; rfl

/-- **The disk collapse with an added basepoint.**
For $d>0$, the closed $d$-disk maps to the $d$-sphere by identifying its boundary to the
north pole. For $d=0$ the disk maps to the south pole of the two-point sphere; the north
pole is the separately adjoined basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, proof of Lemma 2.34(a), p. 137, for the disk quotient in
positive dimension. The choice of poles and the pointed convention at zero are made here. -/
def diskProjection : (d : ℕ) → TopCat.disk.{0} d ⟶ TopCat.sphere.{0} d
  | 0 => zeroDiskMap
  | d + 1 => diskMap (d + 1)

lemma diskProjection_zero (x : TopCat.disk.{0} 0) :
    diskProjection 0 x = ULift.up (southPt 0) := by rfl

/-- **The basepoint fiber of the disk projection.**
A point of the closed $d$-disk maps to the north pole if and only if it lies on the boundary.
At $d=0$ the boundary and the fiber are both empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, p. 8, and §2.2, p. 137, for the positive-dimensional
boundary identification; the pointed zero-dimensional case follows here. -/
theorem diskProjection_eq_north_iff (d : ℕ) (x : TopCat.disk.{0} d) :
    diskProjection d x = ULift.up (northPt d) ↔ ‖x.down.val‖ = 1 := by
  cases d with
  | zero =>
    rw [diskProjection_zero, Subsingleton.elim x.down.val 0, norm_zero]
    exact iff_of_false (fun h => northPt_ne_southPt 0 (congrArg ULift.down h).symm) zero_ne_one
  | succ d =>
    change ULift.up _ = ULift.up _ ↔ _
    rw [ULift.up.injEq]
    exact diskBoundaryQuotientSphere_eq_pole_iff (E (d + 1)) (by simp [E]) _ x.down

/-- **Pointed disk collapse as a topological pushout.**
For every nonnegative $d$, the $d$-sphere is the pushout of the boundary inclusion into
the closed $d$-disk along the unique map from the boundary to a point. The point maps to
the north pole; the disk maps by the disk projection. For $d=0$ the boundary is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, proof of Lemma 2.34(a), p. 137, for the positive-dimensional
cell quotient. The pointed universal property, including $d=0$, is derived here. -/
theorem diskSquare (d : ℕ) : IsPushout (TopCat.isTerminalPUnit.from (TopCat.diskBoundary.{0} d))
    (TopCat.diskBoundaryInclusion d) (TopCat.const (ULift.up (northPt d))) (diskProjection d) := by
  cases d with
  | zero => exact zeroDisk
  | succ d => exact positiveDisk _

end AlgebraicTopology.PointedDiskQuotient
