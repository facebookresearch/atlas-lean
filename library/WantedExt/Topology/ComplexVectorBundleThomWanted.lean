/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import MathlibExt.Topology.Homotopy.SmashProduct

set_option autoImplicit false

@[expose] public noncomputable section

open CategoryTheory
open MathlibExt.Topology.SmashProductWanted

namespace WantedExt.Topology.ComplexVectorBundleThomWanted

/-- **Closed unit disk.**
The closed unit disk of a normed space: vectors `a` satisfying `‖a‖ ≤ 1`. -/
abbrev UnitDisk (A : Type) [NormedAddCommGroup A] := { a : A // ‖a‖ ≤ 1 }

/-- **Unit disk bundle.**
The unit disk bundle `D(E)` for the chosen fibre norms: total-space points `v`
satisfying `‖v.snd‖ ≤ 1`. -/
abbrev DiskBundle (X F : Type) (E : X → Type) [∀ x, NormedAddCommGroup (E x)] :=
  { v : Bundle.TotalSpace F E // ‖v.snd‖ ≤ 1 }

/-- **Unit sphere bundle.**
The unit sphere bundle `S(E)`: points `v` of the disk bundle satisfying
`‖v.val.snd‖ = 1`. -/
def sphereBundle (X F : Type) (E : X → Type) [∀ x, NormedAddCommGroup (E x)] :
    Set (DiskBundle X F E) := { v | ‖v.val.snd‖ = 1 }

/-- **Collapsed points of the based quotient.**
The predicate on `A ⊕ PUnit` that holds exactly on the collapsed subset
`Sum.inl '' S ∪ Set.range Sum.inr`: it holds on `Sum.inl a` iff `a ∈ S`, and on every added
point `Sum.inr p`. -/
def collapsed (A : Type) (S : Set A) : A ⊕ PUnit → Prop :=
  Sum.elim (fun a => a ∈ S) (fun _ => True)

/-- **Based quotient data.**
Data for the based quotient of `A` by `S`, using an added point even when `S` is empty.
The continuous map `projection : A ⊕ PUnit → T.right` is a quotient map onto `T.right`, as
required by `quotient_map`. The field `eq_iff` says that `projection a = projection b` exactly
when `a = b` or both representatives satisfy `collapsed A S`. The field `basepoint_iff` says
that `projection a = T.hom PUnit.unit` exactly when `collapsed A S a`. -/
structure ThomQuotient (A : Type) [TopologicalSpace A] (S : Set A)
    (T : PointedTopCat) where
  projection : C(A ⊕ PUnit, T.right)
  quotient_map : Topology.IsQuotientMap projection
  eq_iff (a b : A ⊕ PUnit) :
    projection a = projection b ↔ a = b ∨ (collapsed A S a ∧ collapsed A S b)
  basepoint_iff (a : A ⊕ PUnit) :
    projection a = T.hom PUnit.unit ↔ collapsed A S a

/-- **Fibre-disk vectors lie in the disk bundle.**
A vector `v` in the unit disk of the fibre over `x` gives the total-space point
`Bundle.TotalSpace.mk x v.val` whose fibre norm is at most `1`. -/
theorem fibreDisk_mem (X F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] (x : X) (v : UnitDisk (E x)) :
    ‖(Bundle.TotalSpace.mk x v.val : Bundle.TotalSpace F E).snd‖ ≤ 1 :=
  v.property

/-- **Fibre-disk inclusion.**
The inclusion of the unit disk of the fibre over `x` into the total disk bundle,
sending `v` to `Bundle.TotalSpace.mk x v.val`, with its norm bound supplied by `fibreDisk_mem`. -/
def fibreDiskInclusion (X F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] (x : X) (v : UnitDisk (E x)) :
    DiskBundle X F E :=
  ⟨Bundle.TotalSpace.mk x v.val, fibreDisk_mem X F E x v⟩

/-- **Fibre data of the Thom space.**
Fibre quotient data at `x` and its map to the total Thom quotient `T`.
The field `fibre` is a based space, and `quotient` presents it as the based quotient of the
closed unit disk of `E x` by its unit sphere `{v | ‖v.val‖ = 1}`, with the added point collapsed.
The field `sphere` is an underlying-space homeomorphism from `fibre.right` to the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*r+1))) 1`, representing `S^(2r)`.

The based map `inclusion : fibre ⟶ T` agrees with the total Thom projection on disk
representatives: `inclusion_disk` requires
`inclusion.right (quotient.projection (Sum.inl v)) =
  q.projection (Sum.inl (fibreDiskInclusion X F E x v))` for every fibre-disk vector `v`.
The field `sphereMap` is a continuous map from this unit sphere to `T.right`, and `sphereMap_eq`
requires `sphereMap (sphere a) = inclusion.right a` for every `a : fibre.right`. -/
structure FibreThomData (X : TopCat) (F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    (r : ℕ) (T : PointedTopCat)
    (q : ThomQuotient (DiskBundle X F E) (sphereBundle X F E) T) (x : X) where
  fibre : PointedTopCat
  quotient : ThomQuotient (UnitDisk (E x)) { v | ‖v.val‖ = 1 } fibre
  sphere : fibre.right ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*r+1))) 1
  inclusion : fibre ⟶ T
  inclusion_disk (v : UnitDisk (E x)) :
    inclusion.right (quotient.projection (Sum.inl v)) =
      q.projection (Sum.inl (fibreDiskInclusion X F E x v))
  sphereMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*r+1))) 1, T.right)
  sphereMap_eq (a : fibre.right) : sphereMap (sphere a) = inclusion.right a

/-- **Round disk bundle of the sum with a trivial line.**
The round unit disk bundle of the orthogonal sum with a trivial complex line:
total-space points `v` satisfying `‖v.snd.1‖ ^ 2 + ‖v.snd.2‖ ^ 2 ≤ 1`. -/
abbrev SumDiskBundle (X F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] :=
  { v : Bundle.TotalSpace (F × ℂ) (fun x => E x × Bundle.Trivial X ℂ x) //
    ‖v.snd.1‖ ^ 2 + ‖v.snd.2‖ ^ 2 ≤ 1 }

/-- **Round sphere bundle of the sum with a trivial line.**
The round unit sphere bundle of the orthogonal sum with a trivial complex line:
points `v` of the round disk bundle satisfying `‖v.val.snd.1‖ ^ 2 + ‖v.val.snd.2‖ ^ 2 = 1`. -/
def sumSphereBundle (X F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] : Set (SumDiskBundle X F E) :=
  { v | ‖v.val.snd.1‖ ^ 2 + ‖v.val.snd.2‖ ^ 2 = 1 }

/-- **Line-extension data of the Thom space.**
Data comparing the Thom quotient after adding a trivial complex line with double
suspension, represented by the smash product with the complex disk quotient.
The field `line` is a based compactly generated weak Hausdorff space; `lineQuotient` presents
it as `D²/S¹`, the based quotient of `UnitDisk ℂ` by `{z | ‖z.val‖ = 1}`.
The field `lineSphere` is an underlying-space homeomorphism from `line.val.right` to the unit
sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, representing `S²`.

The field `sum` is a based compactly generated weak Hausdorff space, and `sumQuotient`
presents it as the based quotient of the round disk bundle `SumDiskBundle X F E` by its
round sphere bundle `sumSphereBundle X F E`. The field `diskHomeomorph` is a homeomorphism
from this round disk bundle to `DiskBundle X F E × UnitDisk ℂ`. For every round-disk point
`v`, `boundary_iff` requires
`v ∈ sumSphereBundle X F E ↔
  (diskHomeomorph v).1 ∈ sphereBundle X F E ∨ ‖(diskHomeomorph v).2.val‖ = 1`.

The field `equivalence : sum.val ≅ smashProduct.obj T line` is a based homeomorphism,
an isomorphism in `PointedTopCat`. For every `v : DiskBundle X F E` and `z : UnitDisk ℂ`,
`on_disks` requires that it send the class of `diskHomeomorph.symm (v, z)` to
`smashProduct.quotient T line
  (q.projection (Sum.inl v), lineQuotient.projection (Sum.inl z))`. -/
structure LineExtensionData (X : TopCat) (F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    (T : BasedSpace)
    (q : ThomQuotient (DiskBundle X F E) (sphereBundle X F E) T.val) where
  line : BasedSpace
  lineQuotient : ThomQuotient (UnitDisk ℂ) { z | ‖z.val‖ = 1 } line.val
  lineSphere : line.val.right ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  sum : BasedSpace
  sumQuotient : ThomQuotient (SumDiskBundle X F E) (sumSphereBundle X F E) sum.val
  diskHomeomorph : SumDiskBundle X F E ≃ₜ DiskBundle X F E × UnitDisk ℂ
  boundary_iff (v : SumDiskBundle X F E) :
    v ∈ sumSphereBundle X F E ↔
      (diskHomeomorph v).1 ∈ sphereBundle X F E ∨ ‖(diskHomeomorph v).2.val‖ = 1
  equivalence : sum.val ≅ smashProduct.obj T line
  on_disks (v : DiskBundle X F E) (z : UnitDisk ℂ) :
    equivalence.hom.right
        (sumQuotient.projection (Sum.inl (diskHomeomorph.symm (v, z)))) =
      smashProduct.quotient T line
        (q.projection (Sum.inl v), lineQuotient.projection (Sum.inl z))

/-- **Thom space data.**
Data for the Thom space with its empty-sphere, zero-rank, fibre, compactification
and line-extension refinements. The field `thom` is a based compactly generated weak Hausdorff
space, and `quotient` presents it as the based quotient of `DiskBundle X F E ⊕ PUnit`,
collapsing precisely `sphereBundle X F E` together with the added point, as specified by
`ThomQuotient`.

The field `empty_sphere` requires, if `sphereBundle X F E = ∅`, a based homeomorphism from
`thom.val` to `D(E)₊`, represented by
`PointedTopCat.addBasepoint.obj (TopCat.of (DiskBundle X F E))`.
The field `zero_rank` requires, if `r = 0`, a based homeomorphism from `thom.val` to `X₊`,
represented by `PointedTopCat.addBasepoint.obj X`.
The field `fibre` supplies `FibreThomData X F E r thom.val quotient x` for every `x : X`
under the condition `0 < r`.
The field `compact_base` requires, if `CompactSpace X`, a based homeomorphism from `thom.val`
to the one-point compactification of the total space, pointed at infinity and represented by
`PointedTopCat.onePointPointed (Bundle.TotalSpace F E)`.
The field `line_extension` supplies `LineExtensionData X F E thom quotient`.
Every categorical isomorphism `≅` here is a based homeomorphism, an isomorphism in
`PointedTopCat`; the `Nonempty` fields assert that such an isomorphism exists. -/
structure ThomSpaceData (X : TopCat) (F : Type) (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    (r : ℕ) where
  thom : BasedSpace
  quotient : ThomQuotient (DiskBundle X F E) (sphereBundle X F E) thom.val
  empty_sphere : sphereBundle X F E = ∅ →
    Nonempty (thom.val ≅ PointedTopCat.addBasepoint.obj (TopCat.of (DiskBundle X F E)))
  zero_rank : r = 0 → Nonempty (thom.val ≅ PointedTopCat.addBasepoint.obj X)
  fibre (hr : 0 < r) (x : X) : FibreThomData X F E r thom.val quotient x
  compact_base : CompactSpace X →
    Nonempty (thom.val ≅ PointedTopCat.onePointPointed (Bundle.TotalSpace F E))
  line_extension : LineExtensionData X F E thom quotient

/-- **Thom space of a finite-rank complex vector bundle.** Let `X` carry a categorical CW
structure and let `E` be a complex vector bundle with model fibre `F` of complex dimension `r`.
Choose Hermitian inner products on its fibres whose induced norm is continuous on the total
space. The Thom space is the based quotient `D(E)/S(E)`. If `S(E)` is empty, it is based
homeomorphic to `D(E)₊`; if `r = 0`, it is based homeomorphic to `X₊`.
It is compactly generated and weak Hausdorff, so the implemented
smash product applies without assuming these properties of the output.

For `r > 0`, the fibre disk quotient `D^(2r)/S^(2r−1)` is homeomorphic to `S^(2r)`, represented
by `Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*r+1))) 1`. At every `x : X`, its based map
into the Thom space agrees with the total Thom projection on fibre-disk representatives.
The continuous map from `S^(2r)` agrees with this based inclusion through the underlying-space
homeomorphism. If the base is compact, the Thom space is based
homeomorphic to the one-point compactification of the total space.

For the orthogonal sum with a trivial complex line, the round disk bundle is homeomorphic to
`D(E) × D²`, taking its sphere bundle to `S(E) × D² ∪ D(E) × S¹`. The resulting based quotient
is based homeomorphic to `Th(E) ∧ (D²/S¹)`, namely `Σ² Th(E)`, and the comparison agrees with
the smash projection on product-disk representatives. The complex disk quotient is explicitly
homeomorphic to `S²` as an underlying space. Each categorical isomorphism `≅` in the returned
data is a based homeomorphism in `PointedTopCat`.

Sources: D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, §4.1;
A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §4.1, “Thom Spaces.” -/
def_wanted complex_vector_bundle_thom (X : TopCat) (c : TopCat.CWComplex X)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    (r : ℕ) (rank_eq : Module.finrank ℂ F = r)
    (continuous_norm : Continuous (fun v : Bundle.TotalSpace F E => ‖v.snd‖)) :
    ThomSpaceData X F E r

end WantedExt.Topology.ComplexVectorBundleThomWanted
