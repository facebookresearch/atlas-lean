/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactArrowSequenceTransport
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Original module range factorizations and their two canonical short exact sequences

For an arbitrary ring \(R\) and a native module arrow \(f:M\to N\), use its
actual linear range. Native image isomorphisms transport every genuine arrow
square to maps of that same range; no new image object is chosen.

The actual range-restricted arrow is epic, and its native kernel sequence is
short exact. The actual range inclusion is monic, and its native cokernel
sequence is short exact. Native module kernel and cokernel isomorphisms retain
\(\ker f\) and \(N/\operatorname{im}f\) as their preferred endpoints.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]

/-- **An actual module arrow square transports the original linear range.**
For \(\alpha:f\to g\) in \(\operatorname{Arrow}(\operatorname{ModuleCat}R)\),
conjugate the native image map by the native image-to-range isomorphisms.
Its source and target are the original linear ranges of \(f,g\).

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleRangeMap {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    ModuleCat.of R f.hom.hom.range ⟶ ModuleCat.of R g.hom.hom.range :=
  (ModuleCat.imageIsoRange f.hom).inv ≫ image.map α ≫ (ModuleCat.imageIsoRange g.hom).hom

/-- **The original range transport retains the literal inclusion square.**
For the same actual \(\alpha\), inclusion after its native range map equals
its original target component after the original source range inclusion.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
@[reassoc]
theorem moduleRangeMap_subtype {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    moduleRangeMap α ≫ ModuleCat.ofHom g.hom.hom.range.subtype =
      ModuleCat.ofHom f.hom.hom.range.subtype ≫ α.right := by
  rw [moduleRangeMap, Category.assoc, ModuleCat.imageIsoRange_hom_subtype,
    image.map_ι, ← Category.assoc, ModuleCat.imageIsoRange_inv_image_ι]

/-- **The original epic range restriction retains the full module arrow.**
For any actual \(f:M\to N\), its range restriction followed by the native
range subtype is precisely the original \(f\).

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
@[reassoc]
theorem moduleRangeRestrict_subtype (f : Arrow (ModuleCat.{v} R)) :
    ModuleCat.ofHom f.hom.hom.rangeRestrict ≫ ModuleCat.ofHom f.hom.hom.range.subtype =
      f.hom := by
  apply ModuleCat.hom_ext
  exact LinearMap.subtype_comp_rangeRestrict f.hom.hom

/-- **Original identity squares give identity range maps.**
The native identity image map and both roundtrips of the original image-to-range
isomorphism give the actual identity on the same linear range.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
theorem moduleRangeMap_id (f : Arrow (ModuleCat.{v} R)) : moduleRangeMap (𝟙 f) = 𝟙 _ := by
  simp only [moduleRangeMap, image.map_id, Category.id_comp, Iso.inv_hom_id]

/-- **Original source-square composition gives ordered range-map composition.**
For composable actual \(\alpha,\beta\), use native image-map composition and
the original middle image/range roundtrip, retaining the same source squares.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
theorem moduleRangeMap_comp {f g h : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) (β : g ⟶ h) :
    moduleRangeMap (α ≫ β) = moduleRangeMap α ≫ moduleRangeMap β := by
  simp only [moduleRangeMap, image.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The epic part of the original module arrow is functorial in actual source squares.**
Its object is the original range restriction \(M\to\operatorname{im}f\).
Its map has original source component and the actual native range transport.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleRangeRestrictArrowFunctor : Arrow (ModuleCat.{v} R) ⥤ Arrow (ModuleCat.{v} R) where
  obj f := Arrow.mk (ModuleCat.ofHom f.hom.hom.rangeRestrict)
  map {f g} α := Arrow.homMk α.left (moduleRangeMap α) (by
    apply (cancel_mono (ModuleCat.ofHom g.hom.hom.range.subtype)).mp
    simpa only [Category.assoc, moduleRangeRestrict_subtype,
      moduleRangeMap_subtype, moduleRangeRestrict_subtype_assoc] using α.w)
  map_id f := by
    apply Arrow.hom_ext
    · rfl
    · exact moduleRangeMap_id f
  map_comp α β := by
    apply Arrow.hom_ext
    · rfl
    · exact moduleRangeMap_comp α β

/-- **The monic part of the original module arrow is functorial in actual source squares.**
Its object is the original subtype \(\operatorname{im}f\to N\).
Its map has the actual original range transport and original target component.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleRangeSubtypeArrowFunctor : Arrow (ModuleCat.{v} R) ⥤ Arrow (ModuleCat.{v} R) where
  obj f := Arrow.mk (ModuleCat.ofHom f.hom.hom.range.subtype)
  map α := Arrow.homMk (moduleRangeMap α) α.right (moduleRangeMap_subtype α)
  map_id f := by
    apply Arrow.hom_ext
    · exact moduleRangeMap_id f
    · rfl
  map_comp α β := by
    apply Arrow.hom_ext
    · exact moduleRangeMap_comp α β
    · rfl

/-- **The actual range restriction of every original module arrow is epic.**
For arbitrary ring \(R\) and native \(f:M\to N\), native linear range
restriction is surjective, so its actual module arrow is epic.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
instance moduleRangeRestrictArrow_epi (f : Arrow (ModuleCat.{v} R)) :
    Epi (moduleRangeRestrictArrowFunctor.obj f).hom :=
  (ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict f.hom.hom)

/-- **The actual range subtype of every original module arrow is monic.**
Its native linear subtype is injective, retaining the original image
representatives. Native module monicity gives the actual monic arrow.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
instance moduleRangeSubtypeArrow_mono (f : Arrow (ModuleCat.{v} R)) :
    Mono (moduleRangeSubtypeArrowFunctor.obj f).hom :=
  (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- **The original kernel-to-range short exact sequence is a functor of actual module arrows.**
Use the native kernel sequence of the original epic range restriction.
Its maps retain actual source squares and native kernel/range transport.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleKernelRangeSequenceFunctor : Arrow (ModuleCat.{v} R) ⥤ ShortComplex (ModuleCat.{v} R) :=
  moduleRangeRestrictArrowFunctor ⋙ kernelSequenceFunctor

/-- **The original range-to-cokernel short exact sequence is a functor of actual module arrows.**
Use the native cokernel sequence of the original monic range inclusion.
Its maps retain actual range transport and the original target square.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleRangeCokernelSequenceFunctor : Arrow (ModuleCat.{v} R) ⥤ ShortComplex (ModuleCat.{v} R) :=
  moduleRangeSubtypeArrowFunctor ⋙ cokernelSequenceFunctor

/-- **Every original module kernel-to-range sequence is genuinely short exact.**
For actual \(f\), native range restriction is surjective. Its native kernel
sequence therefore has the original monic kernel arrow and epic final arrow.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
theorem moduleKernelRangeSequence_shortExact (f : Arrow (ModuleCat.{v} R)) :
    (moduleKernelRangeSequenceFunctor.obj f).ShortExact := by
  letI : Epi (ModuleCat.ofHom f.hom.hom.rangeRestrict) :=
    (ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict f.hom.hom)
  exact kernelSequence_shortExact _

/-- **Every original module range-to-cokernel sequence is genuinely short exact.**
The native range subtype is injective. Its native cokernel sequence retains
that original monic first arrow and the epic cokernel projection.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
theorem moduleRangeCokernelSequence_shortExact (f : Arrow (ModuleCat.{v} R)) :
    (moduleRangeCokernelSequenceFunctor.obj f).ShortExact := by
  letI : Mono (ModuleCat.ofHom f.hom.hom.range.subtype) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  exact cokernelSequence_shortExact _

/-- **The first original endpoint is the actual linear kernel of the original full arrow.**
For \(f\), native module kernel/range restriction comparisons identify the
kernel-sequence object with \(\ker f\), retaining its original representatives.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleKernelRangeSequence_firstIso (f : Arrow (ModuleCat.{v} R)) :
    (moduleKernelRangeSequenceFunctor.obj f).X₁ ≅ ModuleCat.of R f.hom.hom.ker :=
  ModuleCat.kernelIsoKer (ModuleCat.ofHom f.hom.hom.rangeRestrict) ≪≫
    (LinearEquiv.ofEq _ _ (LinearMap.ker_rangeRestrict f.hom.hom)).toModuleIso

/-- **The last original endpoint is the actual quotient by the original full range.**
Native module cokernel and range-subtype comparisons give
\(N/\operatorname{im}f\), with original quotient representatives unchanged.

Let \(R\) be any ring and \(M,N\) native \(R\)-modules in an arbitrary common carrier
universe. The input \(f:M\to N\) and every \(\alpha:f\to g\) is an actual native module arrow
or source square; \(\operatorname{im}f\) denotes its original linear range.

Source: derived here.
-/
def moduleRangeCokernelSequence_lastIso (f : Arrow (ModuleCat.{v} R)) :
    (moduleRangeCokernelSequenceFunctor.obj f).X₃ ≅ ModuleCat.of R (f.right ⧸ f.hom.hom.range) :=
  ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom f.hom.hom.range.subtype) ≪≫
    (Submodule.quotEquivOfEq (Submodule.range_subtype f.hom.hom.range)).toModuleIso

end CategoryTheory.ShortComplex
