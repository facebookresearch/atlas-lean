/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Basic
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-!
# Pullback algebras of framed square-zero extensions

For a framed extension E→S and a k-algebra map f : S′→S, the pullback algebra
consists of pairs $(a, s')$ satisfying $\operatorname{proj}(a) = f(s')$. Its projection to S′
is surjective because the original projection is surjective. Its kernel has
zero second coordinate and first coordinate in the original square-zero kernel.

The compatible-pair lift proves the universal property and constructs an actual
limit of the cospan E→S←S′. The base ring and algebra carriers have independent
universes; the construction uses no ambient instance asserting existence of limits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
variable {M : ModuleCat.{u} ↥S}

/-- The literal equalizer subalgebra of E×S′ defining the base pullback. -/
def basePullbackAlgebra (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    Subalgebra k (↥e.E × ↥S') :=
  AlgHom.equalizer (e.proj.hom.comp (AlgHom.fst k ↥e.E ↥S'))
    (f.hom.comp (AlgHom.snd k ↥e.E ↥S'))

/-- A pair belongs to the pullback exactly when its images in S agree. -/
@[simp]
theorem mem_basePullbackAlgebra (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥e.E × ↥S') :
    x ∈ e.basePullbackAlgebra f ↔ e.proj.hom x.1 = f.hom x.2 := Iff.rfl

/-- The extending k-algebra of the base pullback. -/
def basePullbackRing (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    CommAlgCat.{u} k := CommAlgCat.of k ↥(e.basePullbackAlgebra f)

/-- A compatible pair is an actual element of the pullback algebra. -/
def basePullbackMk (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (a : ↥e.E) (s : ↥S') (h : e.proj.hom a = f.hom s) :
    ↥(e.basePullbackRing f) := ⟨(a, s), h⟩

/-- The underlying coordinates of the compatible-pair constructor. -/
@[simp]
theorem basePullbackMk_val (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (a : ↥e.E) (s : ↥S') (h : e.proj.hom a = f.hom s) :
    (e.basePullbackMk f a s h).val = (a, s) := rfl

/-- The first coordinate maps the pullback algebra to the original extension. -/
def basePullbackFst (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    e.basePullbackRing f ⟶ e.E :=
  CommAlgCat.ofHom ((AlgHom.fst k ↥e.E ↥S').comp (e.basePullbackAlgebra f).val)

/-- The pullback projection maps a pair to its new base coordinate. -/
def basePullbackProj (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    e.basePullbackRing f ⟶ S' :=
  CommAlgCat.ofHom ((AlgHom.snd k ↥e.E ↥S').comp (e.basePullbackAlgebra f).val)

/-- The first algebra map evaluates on the first literal coordinate. -/
@[simp]
theorem basePullbackFst_apply (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥(e.basePullbackRing f)) : (e.basePullbackFst f).hom x = x.val.1 := rfl

/-- The new projection evaluates on the second literal coordinate. -/
@[simp]
theorem basePullbackProj_apply (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥(e.basePullbackRing f)) : (e.basePullbackProj f).hom x = x.val.2 := rfl

/-- The first map sends a compatible pair to its chosen original lift. -/
@[simp]
theorem basePullbackFst_mk (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (a : ↥e.E) (s : ↥S') (h : e.proj.hom a = f.hom s) :
    (e.basePullbackFst f).hom (e.basePullbackMk f a s h) = a := rfl

/-- The projection sends a compatible pair to its chosen new base element. -/
@[simp]
theorem basePullbackProj_mk (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (a : ↥e.E) (s : ↥S') (h : e.proj.hom a = f.hom s) :
    (e.basePullbackProj f).hom (e.basePullbackMk f a s h) = s := rfl

/-- The square of the two algebra projections commutes. -/
theorem basePullback_comm (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    e.basePullbackFst f ≫ e.proj = e.basePullbackProj f ≫ f := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact x.property

/-- Every element of S′ lifts by lifting its image under f in the original extension. -/
theorem basePullbackProj_surjective (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    Function.Surjective (e.basePullbackProj f).hom := by
  intro s
  obtain ⟨a, ha⟩ := e.proj_surj (f.hom s)
  exact ⟨e.basePullbackMk f a s ha, rfl⟩

/-- The two literal coordinates determine a pullback element. -/
@[ext]
theorem basePullback_ext (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {x y : ↥(e.basePullbackRing f)}
    (h₁ : (e.basePullbackFst f).hom x = (e.basePullbackFst f).hom y)
    (h₂ : (e.basePullbackProj f).hom x = (e.basePullbackProj f).hom y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Equality of algebra maps into the pullback is detected by the two projections. -/
theorem basePullbackHom_ext (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {Z : CommAlgCat.{u} k} {a b : Z ⟶ e.basePullbackRing f}
    (h₁ : a ≫ e.basePullbackFst f = b ≫ e.basePullbackFst f)
    (h₂ : a ≫ e.basePullbackProj f = b ≫ e.basePullbackProj f) : a = b := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  apply e.basePullback_ext f
  · exact congrArg (fun q : Z ⟶ e.E => q.hom z) h₁
  · exact congrArg (fun q : Z ⟶ S' => q.hom z) h₂

/-- Compatible algebra maps define a map into the literal pullback algebra. -/
def basePullbackLift (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {Z : CommAlgCat.{u} k} (a : Z ⟶ e.E) (b : Z ⟶ S')
    (h : a ≫ e.proj = b ≫ f) : Z ⟶ e.basePullbackRing f :=
  CommAlgCat.ofHom ((a.hom.prod b.hom).codRestrict (e.basePullbackAlgebra f) fun z =>
    congrArg (fun q : Z ⟶ S => q.hom z) h)

/-- The compatible-map lift is the literal pair of the two input values. -/
@[simp]
theorem basePullbackLift_val (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {Z : CommAlgCat.{u} k} (a : Z ⟶ e.E) (b : Z ⟶ S')
    (h : a ≫ e.proj = b ≫ f) (z : ↥Z) :
    ((e.basePullbackLift f a b h).hom z).val = (a.hom z, b.hom z) := rfl

/-- The lift factors its first input through the original extension coordinate. -/
@[simp]
theorem basePullbackLift_fst (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {Z : CommAlgCat.{u} k} (a : Z ⟶ e.E) (b : Z ⟶ S')
    (h : a ≫ e.proj = b ≫ f) :
    e.basePullbackLift f a b h ≫ e.basePullbackFst f = a := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  rfl

/-- The lift factors its second input through the new base projection. -/
@[simp]
theorem basePullbackLift_proj (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    {Z : CommAlgCat.{u} k} (a : Z ⟶ e.E) (b : Z ⟶ S')
    (h : a ≫ e.proj = b ≫ f) :
    e.basePullbackLift f a b h ≫ e.basePullbackProj f = b := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  rfl

/-- The literal pullback algebra and its two projections form a cospan cone. -/
def basePullbackCone (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    PullbackCone e.proj f :=
  PullbackCone.mk (e.basePullbackFst f) (e.basePullbackProj f) (e.basePullback_comm f)

/-- The explicit compatible-pair lift makes the pullback cone a limit. -/
def basePullbackIsLimit (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    IsLimit (e.basePullbackCone f) := by
  refine PullbackCone.IsLimit.mk (e.basePullback_comm f)
    (fun c => e.basePullbackLift f c.fst c.snd c.condition)
    (fun c => e.basePullbackLift_fst f c.fst c.snd c.condition)
    (fun c => e.basePullbackLift_proj f c.fst c.snd c.condition) ?_
  intro c m h₁ h₂
  apply e.basePullbackHom_ext f
  · exact h₁.trans (e.basePullbackLift_fst f c.fst c.snd c.condition).symm
  · exact h₂.trans (e.basePullbackLift_proj f c.fst c.snd c.condition).symm

/-- An element of the projection kernel has zero new base coordinate. -/
theorem basePullbackKernel_snd_zero (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom)) : x.val.val.2 = 0 :=
  x.property

/-- Its first coordinate is in the original framed kernel. -/
theorem basePullbackKernel_fst_mem (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom)) :
    x.val.val.1 ∈ e.ker := by
  rw [e.ker_eq]
  let y : ↥(e.basePullbackAlgebra f) := x.val
  change e.proj.hom y.val.1 = 0
  calc
    e.proj.hom y.val.1 = f.hom y.val.2 := y.property
    _ = f.hom 0 := congrArg f.hom (e.basePullbackKernel_snd_zero f x)
    _ = 0 := map_zero f.hom

/-- The first coordinate maps the actual projection kernel into the original kernel. -/
def basePullbackKernelFst (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom) →+ ↥e.ker where
  toFun x := ⟨x.val.val.1, e.basePullbackKernel_fst_mem f x⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The kernel first-coordinate map is the actual first-coordinate inclusion. -/
@[simp]
theorem basePullbackKernelFst_apply (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x : ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom)) :
    (e.basePullbackKernelFst f x).val = x.val.val.1 := rfl

/-- The original kernel coordinate determines a pullback projection-kernel element. -/
theorem basePullbackKernelFst_injective (e : FramedSquareZeroExtension S M) (f : S' ⟶ S) :
    Function.Injective (e.basePullbackKernelFst f) := by
  intro x y h
  apply Subtype.ext
  apply e.basePullback_ext f
  · exact congrArg Subtype.val h
  · change x.val.val.2 = y.val.val.2
    rw [e.basePullbackKernel_snd_zero f x, e.basePullbackKernel_snd_zero f y]

/-- Multiplication by a pullback element preserves the projection kernel. -/
theorem basePullback_mul_kernel_mem (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (a : ↥(e.basePullbackRing f))
    (x : ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom)) :
    a * x.val ∈ RingHom.ker (e.basePullbackProj f).hom.toRingHom := by
  change (e.basePullbackProj f).hom (a * x.val) = 0
  have hx : (e.basePullbackProj f).hom x.val = 0 := x.property
  rw [map_mul, hx, mul_zero]

/-- Multiplication on framed kernel coordinates restricts the original scalar action along f. -/
theorem basePullbackKernel_frame_mul (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (a : ↥(e.basePullbackRing f))
    (x : ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom)) :
    e.kerIso (e.basePullbackKernelFst f
      ⟨a * x.val, e.basePullback_mul_kernel_mem f a x⟩) =
      f.hom ((e.basePullbackProj f).hom a) • e.kerIso (e.basePullbackKernelFst f x) := by
  letI := e.kerMod
  have h : e.basePullbackKernelFst f
      ⟨a * x.val, e.basePullback_mul_kernel_mem f a x⟩ =
      f.hom a.val.2 • e.basePullbackKernelFst f x := by
    apply Subtype.ext
    exact (e.smul_eq_lift_mul (f.hom a.val.2)
      (e.basePullbackKernelFst f x) a.val.1 a.property).symm
  rw [h, e.kerIso.map_smul, e.basePullbackProj_apply]

/-- Products of two pullback projection-kernel elements vanish in both coordinates. -/
theorem basePullbackKernel_mul_eq_zero (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (x y : ↥(RingHom.ker (e.basePullbackProj f).hom.toRingHom)) : x.val * y.val = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change x.val.val.1 * y.val.val.1 = 0
    have h := Ideal.mul_mem_mul (e.basePullbackKernel_fst_mem f x)
      (e.basePullbackKernel_fst_mem f y)
    rw [e.sqZero] at h
    exact Ideal.mem_bot.mp h
  · change x.val.val.2 * y.val.val.2 = 0
    rw [e.basePullbackKernel_snd_zero f x, zero_mul]

end CommAlgCat.FramedSquareZeroExtension
