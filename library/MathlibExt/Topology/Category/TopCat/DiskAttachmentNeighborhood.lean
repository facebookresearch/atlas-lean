/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import MathlibExt.Topology.Category.TopCat.PushoutComplement
import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
import Mathlib.Topology.CompactOpen

/-!
# An open neighborhood of the old stage after attaching a disk

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, pp. 5–7, and §2.1, p. 114 (good pairs and CW pairs);
  §2.2, proof of Lemma 2.34(a), p. 137. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Topology Set Function Metric
open scoped unitInterval

namespace AlgebraicTopology.DiskAttachment

variable {d : ℕ} {X Y : TopCat.{0}} {a : TopCat.diskBoundary d ⟶ X}
  {r : X ⟶ Y} {c : TopCat.disk d ⟶ Y}
private abbrev rho (x : TopCat.disk.{0} d) := ‖x.down.val‖

private abbrev Disk (d : ℕ) := TopCat.disk.{0} d
private abbrev Boundary (d : ℕ) := TopCat.diskBoundary.{0} d

private lemma norm_le (x : Disk d) : rho x ≤ 1 := mem_closedBall_zero_iff.mp x.down.property
private lemma norm_boundary (b : Boundary d) : rho (TopCat.diskBoundaryInclusion d b) = 1 :=
  mem_sphere_zero_iff_norm.mp b.down.property

private def stretch (t : I) (x : Disk d) : Disk d :=
  .up (Metric.UnitBallCylinder.radialPath (t, x.down))

private lemma stretch_zero (x : Disk d) : stretch 0 x = x :=
  ULift.ext (Metric.UnitBallCylinder.radialPath_zero x.down)

private lemma stretch_boundary (t : I) (b : Boundary d) :
    stretch t (TopCat.diskBoundaryInclusion d b) = TopCat.diskBoundaryInclusion d b :=
  ULift.ext (Metric.UnitBallCylinder.radialPath_boundary _ _ (norm_boundary b))

private lemma norm_stretch (t : I) (x : Disk d) :
    rho (stretch t x) = rho x / max (1 - (t : ℝ) / 2) (rho x) :=
  Metric.UnitBallCylinder.norm_radialPath t x.down

private lemma stretch_stays (t : I) (x : Disk d) (hx : 1 / 2 < rho x) :
    1 / 2 < rho (stretch t x) := by
  have hp := lt_of_lt_of_le (by linarith : 0 < rho x) (le_max_right (1 - (t : ℝ) / 2) _)
  rw [norm_stretch, lt_div_iff₀ hp]
  linarith [max_le (by linarith [t.2.1] : 1 - (t : ℝ) / 2 ≤ 1) (norm_le x)]

private lemma stretch_finishes (x : Disk d) (hx : 1 / 2 < rho x) :
    stretch 1 x ∈ range (TopCat.diskBoundaryInclusion.{0} d) := by
  have e : rho (stretch 1 x) = 1 := by
    rw [norm_stretch, max_eq_right (by change 1 - (1 : ℝ) / 2 ≤ rho x; linarith),
      div_self (by linarith)]
  exact ⟨.up ⟨_, mem_sphere_zero_iff_norm.mpr e⟩, rfl⟩

private lemma continuous_stretch : Continuous (fun p : Disk d × I => stretch p.2 p.1) :=
  continuous_uliftUp.comp (Metric.UnitBallCylinder.radialPath.continuous.comp
    (continuous_snd.prodMk (continuous_uliftDown.comp continuous_fst)))

variable (sq : IsPushout a (TopCat.diskBoundaryInclusion.{0} d) r c)

private def radius : Y ⟶ TopCat.of ℝ :=
  sq.desc (TopCat.const 1) (TopCat.ofHom ⟨rho, continuous_norm.comp
    (continuous_subtype_val.comp continuous_uliftDown)⟩) (by ext b; exact (norm_boundary b).symm)

private lemma radius_left (x : X) : radius sq (r x) = 1 :=
  ConcreteCategory.congr_hom (sq.inl_desc ..) x
private lemma radius_right (x : TopCat.disk.{0} d) : radius sq (c x) = rho x :=
  ConcreteCategory.congr_hom (sq.inr_desc ..) x

/-- **An outer-shell neighborhood after attaching a disk.**
In a pushout attaching a closed unit $d$-disk to a space $X$ along its boundary, take the set
of points where the map induced on the pushout by the constant $1$ on $X$ and the norm on the
disk exceeds $1/2$. The set is open (by `isOpen_neighborhood`). Membership pulls back to every
point of $X$ and precisely to the points of the disk of norm greater than $1/2$ (by
`old_mem_neighborhood` and `disk_mem_neighborhood`).

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, pp. 522–523, Proposition A.5, for the radial neighborhoods
of CW subcomplexes. Here the collar width is $1/2$ and the old space is arbitrary. -/
def neighborhood : Set Y := (radius sq) ⁻¹' Ioi (1 / 2)

lemma isOpen_neighborhood : IsOpen (neighborhood sq) :=
  isOpen_Ioi.preimage (radius sq).hom.continuous
lemma old_mem_neighborhood (x : X) : r x ∈ neighborhood sq := by
  change 1 / 2 < radius sq (r x); rw [radius_left]; norm_num
lemma disk_mem_neighborhood (x : TopCat.disk.{0} d) :
    c x ∈ neighborhood sq ↔ 1 / 2 < ‖x.down.val‖ := by
  change 1 / 2 < radius sq (c x) ↔ _; rw [radius_right]

private def constantPath (r : X ⟶ Y) : X ⟶ TopCat.of C(I, Y) := TopCat.ofHom
  ⟨fun x => ContinuousMap.const I (r x), ContinuousMap.continuous_const'.comp r.hom.continuous⟩
private def stretchPath (c : TopCat.disk.{0} d ⟶ Y) : TopCat.disk.{0} d ⟶ TopCat.of C(I, Y) :=
  TopCat.ofHom (ContinuousMap.curry
    (⟨fun p => c (stretch p.2 p.1), c.hom.continuous.comp continuous_stretch⟩ :
      C(TopCat.disk d × I, Y)))

include sq in
private lemma compat : a ≫ constantPath r = TopCat.diskBoundaryInclusion d ≫ stretchPath c := by
  ext b t; change r (a b) = c (stretch t (TopCat.diskBoundaryInclusion d b)); rw [stretch_boundary]
  exact ConcreteCategory.congr_hom sq.w b

private def trajectories := sq.desc (constantPath r) (stretchPath c) (compat sq)

private lemma paths_left (x : X) (t : I) : trajectories sq (r x) t = r x := by
  have h := ConcreteCategory.congr_hom (sq.inl_desc (constantPath r) (stretchPath c) (compat sq)) x
  exact congrArg (fun g : C(I, Y) => g t) h
private lemma paths_right (x : TopCat.disk.{0} d) (t : I) :
    trajectories sq (c x) t = c (stretch t x) := by
  have h := ConcreteCategory.congr_hom (sq.inr_desc (constantPath r) (stretchPath c) (compat sq)) x
  exact congrArg (fun g : C(I, Y) => g t) h

include sq in
private lemma covers (y : Y) : (∃ x, r x = y) ∨ ∃ x, c x = y :=
  Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) y

private lemma starts (y : Y) : trajectories sq y 0 = y := by
  rcases covers sq y with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact paths_left sq x 0
  · rw [paths_right, stretch_zero]

private lemma stays (y : neighborhood sq) (t : I) : trajectories sq y.val t ∈ neighborhood sq := by
  rcases covers sq y.val with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [← hx, paths_left]; exact old_mem_neighborhood sq x
  · rw [← hx, paths_right]; apply (disk_mem_neighborhood ..).mpr
    exact stretch_stays t x ((disk_mem_neighborhood sq x).mp (hx.symm ▸ y.property))

private lemma finishes (y : neighborhood sq) : trajectories sq y.val 1 ∈ range r := by
  rcases covers sq y.val with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [← hx, paths_left]; exact mem_range_self x
  · obtain ⟨b, hb⟩ := stretch_finishes x ((disk_mem_neighborhood sq x).mp (hx.symm ▸ y.property))
    rw [← hx, paths_right, ← hb]; exact ⟨a b, ConcreteCategory.congr_hom sq.w b⟩

universe u

private theorem pushoutClosedEmbedding {A D X Y : TopCat.{u}}
    {a : A ⟶ X} {i : A ⟶ D} {r : X ⟶ Y} {c : D ⟶ Y}
    (sq : IsPushout a i r c) (hi : IsClosedEmbedding i) : IsClosedEmbedding r := by
  let H := sq.flip.map (forget TopCat)
  have hr : Function.Injective r :=
    Types.pushoutCocone_inr_injective_of_isColimit H.isColimit hi.injective
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨r.hom.continuous, hr, ?_⟩
  intro F hF
  have hpre : c ⁻¹' (r '' F) = i '' (a ⁻¹' F) := by
    ext y; constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨z, iz, az⟩ :=
        (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit H.isColimit hi.injective y x).mp he.symm
      have e : a z = x := az
      exact ⟨z, show a z ∈ F from e.symm ▸ hx, iz⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨a z, hz, ConcreteCategory.congr_hom sq.w z⟩
  apply (TopCat.isQuotientMap_sumElim_of_isPushout sq).isCoinducing.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  change IsClosed (r ⁻¹' (r '' F)) ∧ IsClosed (c ⁻¹' (r '' F))
  rw [hpre, Set.preimage_image_eq _ hr]
  exact ⟨hF, hi.isClosedMap _ (hF.preimage a.hom.continuous)⟩

-- The usual inclusion, with the concrete topology on the bundled disk and its boundary.
lemma boundaryEmbedding (d : ℕ) : IsClosedEmbedding (TopCat.diskBoundaryInclusion.{0} d) := by
  have : T2Space (TopCat.disk.{0} d) := inferInstanceAs (T2Space (ULift _))
  exact (TopCat.diskBoundaryInclusion.{0} d).hom.continuous.isClosedEmbedding
    ((TopCat.mono_iff_injective _).mp inferInstance)

include sq in
/-- **The old stage is closed and embedded after attaching a disk.**
In the pushout of a disk-boundary inclusion along any attaching map, the image of the
old stage is closed, and its map into the pushout is an embedding. No Hausdorff assumption
on either space is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, pp. 5–7, for the attachment construction. Closed embeddedness
of the old stage for an arbitrary attaching space is derived here. -/
lemma isClosedEmbedding_oldStage : IsClosedEmbedding r :=
  pushoutClosedEmbedding sq (boundaryEmbedding d)

include sq in
lemma isClosed_oldStage : IsClosed (range r) := (isClosedEmbedding_oldStage sq).isClosed_range

-- Keep the inclusion, not just an unspecified homotopy equivalence between these spaces.
abbrev oldInclusion : C(X, neighborhood sq) := ⟨fun x => ⟨r x, old_mem_neighborhood sq x⟩,
  r.hom.continuous.subtype_mk _⟩

private def shellPaths : C(I × neighborhood sq, neighborhood sq) :=
  ⟨fun p => ⟨trajectories sq p.2.val p.1, stays sq p.2 p.1⟩,
    (continuous_eval.comp (((trajectories sq).hom.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)).subtype_mk _⟩

/-- **A strong deformation of the attaching neighborhood onto the old stage.**
In a single disk attachment, the outer-shell neighborhood admits a continuous
deformation starting at its identity. It fixes every point of the old stage at all times
and finishes in that stage. This formulation concerns the image of the old stage and does
not require it to be nonempty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, pp. 522–523, Proposition A.5, for the radial deformation
of neighborhoods of CW subcomplexes; §2.1, p. 114, for the good-pair application to nonempty
subcomplexes. The deformation for one disk attached to an arbitrary old space is derived here. -/
theorem exists_deformation : ∃ H : C(I × neighborhood sq, neighborhood sq),
    (∀ z, H (0, z) = z) ∧ (∀ x t, H (t, oldInclusion sq x) = oldInclusion sq x) ∧
      ∀ z, (H (1, z)).val ∈ range r :=
  ⟨shellPaths sq, fun z => Subtype.ext (starts sq z.val),
    fun x t => Subtype.ext (paths_left sq x t), finishes sq⟩

/-- **The old stage is homotopy equivalent to the outer shell.**
In a space obtained by attaching a unit disk, the inclusion of the old stage into
the outer-shell neighborhood is a homotopy equivalence. Its forward map is the old-stage
inclusion, not an unspecified equivalence of the two spaces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Appendix, pp. 522–523, Proposition A.5, for radial retraction onto
a CW subcomplex. The comparison for an arbitrary old space is derived here. -/
def oldEquiv : ContinuousMap.HomotopyEquiv X (neighborhood sq) := by
  let hr := (isClosedEmbedding_oldStage sq).isEmbedding
  let rep : C(neighborhood sq, range r) := ⟨fun y => ⟨trajectories sq y.val 1, finishes sq y⟩,
    ((continuous_eval_const (1 : I)).comp ((trajectories sq).hom.continuous.comp
      continuous_subtype_val)).subtype_mk _⟩
  let ret : C(neighborhood sq, X) := (ContinuousMap.ofClass hr.toHomeomorph.symm).comp rep
  have eq (y : neighborhood sq) : r (ret y) = trajectories sq y.val 1 :=
    congrArg Subtype.val (hr.toHomeomorph.apply_symm_apply (rep y))
  refine ⟨oldInclusion sq, ret, ?_, ?_⟩
  · have e : ret.comp (oldInclusion sq) = ContinuousMap.id X := by
      ext x; apply hr.injective; exact (eq _).trans (paths_left sq x 1)
    rw [e]
  · refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    exact { toContinuousMap := shellPaths sq
            map_zero_left := fun y => Subtype.ext (starts sq y.val)
            map_one_left := fun y => Subtype.ext (eq y).symm }

lemma oldEquiv_toFun : (oldEquiv sq).toFun = oldInclusion sq := by rfl

end AlgebraicTopology.DiskAttachment
