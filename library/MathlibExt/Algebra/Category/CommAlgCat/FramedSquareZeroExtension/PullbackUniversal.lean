/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Pullback

/-!
# Framed maps into a base pullback

An actual extension map over $f : S' \to S$ pairs its extending-algebra map
with its projection to S′. The compatible-pair lift maps it into the literal
fiber E×_S S′. The first-coordinate kernel framing proves that the lift is
relative over its restricted coefficient map.

These factors are unique because the original algebra coordinate is specified
and the new base coordinate is fixed by the extension projection. This gives
equivalences between relative or framed maps into the pullback and the actual
maps over f. The same construction over a further base map retains the native
composition comparison for restriction of scalars.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' S'' : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S}

/-- The kernel framing of the compatible-pair lift reads the original first coordinate. -/
theorem basePullbackLift_frame (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) {Z : CommAlgCat.{u} k} (a : Z ⟶ e.E) (b : Z ⟶ S')
    (h : a ≫ e.proj = b ≫ f) (z : ↥Z)
    (hz : (e.basePullbackLift f a b h).hom z ∈ (e.basePullback f).ker)
    (ha : a.hom z ∈ e.ker) :
    (e.basePullback f).kerIso ⟨(e.basePullbackLift f a b h).hom z, hz⟩ =
      e.kerIso ⟨a.hom z, ha⟩ := by
  let y : ↥(projectionKernel (e.basePullbackProj f)) :=
    ⟨(e.basePullbackLift f a b h).hom z, hz⟩
  change (show M.carrier from (e.basePullback f).kerIso y) =
    (show M.carrier from e.kerIso ⟨a.hom z, ha⟩)
  have hy : e.basePullbackKernelFst f y = (⟨a.hom z, ha⟩ : ↥e.ker) := Subtype.ext rfl
  exact (e.basePullback_kerIso f y).trans (congrArg e.kerIso hy)

section SameBase

variable {N : ModuleCat.{u} ↥S'}

/-- A base-relative map factors through the actual base pullback, retaining
its native restricted coefficient map. -/
def basePullbackFactorRelative (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e) :
    RelativeHom α.hom d (e.basePullback f) where
  hom := e.basePullbackLift f r.hom d.proj r.comm
  comm := e.basePullbackLift_proj f r.hom d.proj r.comm
  frame x hx :=
    (basePullbackLift_frame e f r.hom d.proj r.comm x.val hx
      (r.ker_mem x.val x.property)).trans
        (r.frame x (r.ker_mem x.val x.property))

/-- The factor is the literal pair of the input algebra map and source projection. -/
@[simp]
theorem basePullbackFactorRelative_val (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e) (x : ↥d.E) :
    ((e.basePullbackFactorRelative f α r).hom x).val =
      (r.hom.hom x, d.proj.hom x) := rfl

/-- First projection of the factor is the original extending-algebra map. -/
theorem basePullbackFactorRelative_fst (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e) :
    (e.basePullbackFactorRelative f α r).hom ≫ (e.basePullbackToOriginal f).hom =
      r.hom :=
  e.basePullbackLift_fst f r.hom d.proj r.comm

/-- The new base projection of the factor is the source extension projection. -/
theorem basePullbackFactorRelative_proj (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e) :
    (e.basePullbackFactorRelative f α r).hom ≫ (e.basePullback f).proj = d.proj :=
  (e.basePullbackFactorRelative f α r).comm

/-- The mapped pullback kernel has the prescribed restricted coefficient coordinate. -/
theorem basePullbackFactorRelative_frame (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e) (x : ↥d.ker)
    (hx : (e.basePullbackFactorRelative f α r).hom x.val ∈ (e.basePullback f).ker) :
    (e.basePullback f).kerIso ⟨(e.basePullbackFactorRelative f α r).hom x.val, hx⟩ =
      α (d.kerIso x) :=
  (e.basePullbackFactorRelative f α r).frame x hx

/-- A relative map into the pullback gives the actual map over f by first projection. -/
def basePullbackOriginalMap (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N}
    (r : RelativeHom α.hom d (e.basePullback f)) : BaseHom f α d e where
  hom := r.hom ≫ (e.basePullbackToOriginal f).hom
  comm := by
    rw [Category.assoc, (e.basePullbackToOriginal f).comm, ← Category.assoc, r.comm]
  frame x hx := by
    have hy := r.ker_mem x.val x.property
    exact ((e.basePullbackToOriginal f).frame ⟨r.hom x.val, hy⟩ hx).trans (r.frame x hy)

/-- The original map is the actual first-coordinate composite. -/
@[simp]
theorem basePullbackOriginalMap_hom (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N}
    (r : RelativeHom α.hom d (e.basePullback f)) :
    (e.basePullbackOriginalMap f α r).hom = r.hom ≫ (e.basePullbackToOriginal f).hom := rfl

/-- Relative maps into the pullback are determined by their first composites;
their second composites are fixed by the source extension projection. -/
theorem basePullbackRelativeHom_ext (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N}
    {r t : RelativeHom α.hom d (e.basePullback f)}
    (h : r.hom ≫ (e.basePullbackToOriginal f).hom =
      t.hom ≫ (e.basePullbackToOriginal f).hom) : r = t := by
  apply RelativeHom.ext
  apply e.basePullbackHom_ext f
  · exact h
  · exact r.comm.trans t.comm.symm

/-- The factor is the unique relative map with the specified original algebra map. -/
theorem basePullbackFactorRelative_unique (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e)
    (t : RelativeHom α.hom d (e.basePullback f))
    (h : t.hom ≫ (e.basePullbackToOriginal f).hom = r.hom) :
    t = e.basePullbackFactorRelative f α r := by
  apply basePullbackRelativeHom_ext e f α
  exact h.trans (e.basePullbackFactorRelative_fst f α r).symm

/-- First projection recovers the input base-relative map after factorization. -/
@[simp]
theorem basePullbackOriginalMap_factor (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N} (r : BaseHom f α d e) :
    e.basePullbackOriginalMap f α (e.basePullbackFactorRelative f α r) = r := by
  apply BaseHom.ext
  exact e.basePullbackFactorRelative_fst f α r

/-- Factoring the original first-coordinate map recovers the relative map. -/
@[simp]
theorem basePullbackFactorRelative_original (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    {d : FramedSquareZeroExtension S' N}
    (r : RelativeHom α.hom d (e.basePullback f)) :
    e.basePullbackFactorRelative f α (e.basePullbackOriginalMap f α r) = r := by
  apply basePullbackRelativeHom_ext e f α
  exact e.basePullbackFactorRelative_fst f α (e.basePullbackOriginalMap f α r)

/-- The actual pullback gives an equivalence between relative maps into it
and extension maps over f with the same restricted coefficient morphism. -/
def basePullbackRelativeHomEquiv (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    (d : FramedSquareZeroExtension S' N) :
    RelativeHom α.hom d (e.basePullback f) ≃ BaseHom f α d e where
  toFun r := e.basePullbackOriginalMap f α r
  invFun r := e.basePullbackFactorRelative f α r
  left_inv := e.basePullbackFactorRelative_original f α
  right_inv := e.basePullbackOriginalMap_factor f α

/-- First projection is the forward relative universal equivalence. -/
@[simp]
theorem basePullbackRelativeHomEquiv_apply (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    (d : FramedSquareZeroExtension S' N)
    (r : RelativeHom α.hom d (e.basePullback f)) :
    e.basePullbackRelativeHomEquiv f α d r = e.basePullbackOriginalMap f α r := rfl

/-- The actual paired factor is the inverse relative universal equivalence. -/
@[simp]
theorem basePullbackRelativeHomEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (f : S' ⟶ S) (α : N ⟶ (ModuleCat.restrictScalars f.hom.toRingHom).obj M)
    (d : FramedSquareZeroExtension S' N) (r : BaseHom f α d e) :
    (e.basePullbackRelativeHomEquiv f α d).symm r = e.basePullbackFactorRelative f α r := rfl

end SameBase

section Framed

/-- An identity-coefficient map over f gives an existing framed map into its pullback. -/
def basePullbackFactor (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)}
    (r : BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d e) :
    Hom d (e.basePullback f) :=
  (e.basePullbackFactorRelative f
    (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) r).toHom

/-- First projection of the framed factor is the given actual map. -/
theorem basePullbackFactor_fst (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)}
    (r : BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d e) :
    (e.basePullbackFactor f r).hom ≫ (e.basePullbackToOriginal f).hom = r.hom :=
  e.basePullbackFactorRelative_fst f
    (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) r

/-- The framed factor has the source extension projection as its second coordinate. -/
theorem basePullbackFactor_proj (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)}
    (r : BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d e) :
    (e.basePullbackFactor f r).hom ≫ (e.basePullback f).proj = d.proj :=
  (e.basePullbackFactor f r).comm

/-- Framed maps into the actual pullback are determined by first projection. -/
theorem basePullbackFramedHom_ext (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)}
    {r t : Hom d (e.basePullback f)}
    (h : r.hom ≫ (e.basePullbackToOriginal f).hom =
      t.hom ≫ (e.basePullbackToOriginal f).hom) : r = t := by
  apply Hom.ext
  have heq := basePullbackRelativeHom_ext e f
    (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    (r := RelativeHom.ofHom r) (t := RelativeHom.ofHom t) h
  exact congrArg RelativeHom.hom heq

/-- The paired framed factor is unique among maps with its actual first coordinate. -/
theorem basePullbackFactor_unique (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)}
    (r : BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d e)
    (t : Hom d (e.basePullback f))
    (h : t.hom ≫ (e.basePullbackToOriginal f).hom = r.hom) :
    t = e.basePullbackFactor f r := by
  apply basePullbackFramedHom_ext e f
  exact h.trans (e.basePullbackFactor_fst f r).symm

/-- Framed maps into the pullback correspond to actual identity-coefficient maps over f. -/
def basePullbackHomEquiv (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) :
    Hom d (e.basePullback f) ≃
      BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d e :=
  (RelativeHom.equivHom d (e.basePullback f)).symm.trans
    (e.basePullbackRelativeHomEquiv f
      (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d)

/-- The inverse framed universal equivalence is the constructed factor. -/
@[simp]
theorem basePullbackHomEquiv_symm_apply (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (d : FramedSquareZeroExtension S' ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    (r : BaseHom f (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) d e) :
    (e.basePullbackHomEquiv f d).symm r = e.basePullbackFactor f r := rfl

end Framed

section FurtherBase

variable {P : ModuleCat.{u} ↥S''}

/-- An actual map over g≫f factors over g into the pullback along f. Its coefficient
index retains the native direct-to-iterated restriction comparison. -/
def basePullbackFactorBase (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (g : S'' ⟶ S')
    (β : P ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    {d : FramedSquareZeroExtension S'' P}
    (r : BaseHom (g ≫ f) (BaseHom.compCoefficient g f β
      (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))) d e) :
    BaseHom g β d (e.basePullback f) := by
  have hcompat : r.hom ≫ e.proj = (d.proj ≫ g) ≫ f :=
    r.comm.trans (Category.assoc d.proj g f).symm
  refine
    { hom := e.basePullbackLift f r.hom (d.proj ≫ g) hcompat
      comm := e.basePullbackLift_proj f r.hom (d.proj ≫ g) hcompat
      frame := ?_ }
  intro x hx
  let liftedFrame : M.carrier := (e.basePullback f).kerIso
    ⟨(e.basePullbackLift f r.hom (d.proj ≫ g) hcompat).hom x.val, hx⟩
  let originalFrame : M.carrier :=
    e.kerIso ⟨r.hom x.val, r.ker_mem x.val x.property⟩
  let directCoefficient : M.carrier := (BaseHom.compCoefficient g f β
    (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))) (d.kerIso x)
  let iteratedCoefficient : M.carrier := β (d.kerIso x)
  change liftedFrame = iteratedCoefficient
  calc
    liftedFrame = originalFrame :=
      basePullbackLift_frame e f r.hom (d.proj ≫ g) hcompat x.val hx
        (r.ker_mem x.val x.property)
    _ = directCoefficient :=
      r.frame x (r.ker_mem x.val x.property)
    _ = iteratedCoefficient :=
      BaseHom.compCoefficient_apply g f β
        (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M)) (d.kerIso x)

/-- First projection of the mixed-base factor is the original actual algebra map. -/
theorem basePullbackFactorBase_fst (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (g : S'' ⟶ S')
    (β : P ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    {d : FramedSquareZeroExtension S'' P}
    (r : BaseHom (g ≫ f) (BaseHom.compCoefficient g f β
      (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))) d e) :
    (e.basePullbackFactorBase f g β r).hom ≫ (e.basePullbackToOriginal f).hom = r.hom := by
  dsimp only [basePullbackFactorBase, basePullbackToOriginal, basePullback,
    ofAdditiveFraming]
  exact e.basePullbackLift_fst f r.hom (d.proj ≫ g)
    (r.comm.trans (Category.assoc d.proj g f).symm)

/-- The second coordinate of the mixed-base factor is the source projection followed by g. -/
theorem basePullbackFactorBase_proj (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (g : S'' ⟶ S')
    (β : P ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    {d : FramedSquareZeroExtension S'' P}
    (r : BaseHom (g ≫ f) (BaseHom.compCoefficient g f β
      (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))) d e) :
    (e.basePullbackFactorBase f g β r).hom ≫ (e.basePullback f).proj = d.proj ≫ g :=
  (e.basePullbackFactorBase f g β r).comm

/-- Base-relative maps into the pullback over fixed g and β are determined by first projection. -/
theorem basePullbackBaseHom_ext (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (g : S'' ⟶ S')
    (β : P ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    {d : FramedSquareZeroExtension S'' P} {r t : BaseHom g β d (e.basePullback f)}
    (h : r.hom ≫ (e.basePullbackToOriginal f).hom =
      t.hom ≫ (e.basePullbackToOriginal f).hom) : r = t := by
  apply BaseHom.ext
  apply e.basePullbackHom_ext f
  · exact h
  · exact r.comm.trans t.comm.symm

/-- The mixed-base factor is unique with its actual first coordinate and specified coefficient map. -/
theorem basePullbackFactorBase_unique (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (g : S'' ⟶ S')
    (β : P ⟶ (ModuleCat.restrictScalars g.hom.toRingHom).obj
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))
    {d : FramedSquareZeroExtension S'' P}
    (r : BaseHom (g ≫ f) (BaseHom.compCoefficient g f β
      (𝟙 ((ModuleCat.restrictScalars f.hom.toRingHom).obj M))) d e)
    (t : BaseHom g β d (e.basePullback f))
    (h : t.hom ≫ (e.basePullbackToOriginal f).hom = r.hom) :
    t = e.basePullbackFactorBase f g β r := by
  apply basePullbackBaseHom_ext e f g β
  exact h.trans (e.basePullbackFactorBase_fst f g β r).symm

end FurtherBase

end CommAlgCat.FramedSquareZeroExtension
