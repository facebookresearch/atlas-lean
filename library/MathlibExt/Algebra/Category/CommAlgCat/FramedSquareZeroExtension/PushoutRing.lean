/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Algebra.Opposite

/-!
# The ambient algebra for change of square-zero coefficients

Let E→S be a framed square-zero extension by M and let φ : M→N be S-linear.
The algebra `TrivSqZeroExt E N` uses the E-action on N pulled back along E→S.
Its projection to S has kernel canonically identified, as an additive group,
with M×N. Multiplication by an ambient element acts on these two kernel
coordinates through its image in S.

The sum `(m, n) ↦ φ(m) + n` therefore has an ideal-stable kernel. Quotienting
by this relation changes the coefficient module from M to N. The base ring
has an independent universe; no algebra section or flatness is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M : ModuleCat.{u} ↥S}

/-- The coefficient module becomes an E-module through the projection E→S. -/
abbrev pushoutModule (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    Module ↥e.E N.carrier :=
  Module.compHom N.carrier e.proj.hom.toRingHom

/-- The scalar action of k on the coefficients is the restriction of their S-action. -/
abbrev pushoutBaseModule (N : ModuleCat.{u} ↥S) : Module k N.carrier :=
  Module.compHom N.carrier (algebraMap k ↥S)

/-- The right E-action is the same pulled-back action, using commutativity of E. -/
abbrev pushoutOppositeModule (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) :
    letI := e.pushoutModule N
    Module (↥e.E)ᵐᵒᵖ N.carrier := by
  letI := e.pushoutModule N
  exact Module.compHom N.carrier (RingEquiv.toOpposite ↥e.E).symm.toRingHom

/-- The two E-actions on N agree. -/
theorem pushoutCentralScalar (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    letI := e.pushoutModule N
    letI := e.pushoutOppositeModule N
    IsCentralScalar ↥e.E N.carrier := by
  let := e.pushoutModule N
  let := e.pushoutOppositeModule N
  exact ⟨fun _ _ => rfl⟩

/-- The pulled-back E-action extends the given scalar action of k. -/
theorem pushoutScalarTower (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    letI := pushoutBaseModule N
    letI := e.pushoutModule N
    IsScalarTower k ↥e.E N.carrier := by
  let := pushoutBaseModule N
  let := e.pushoutModule N
  apply IsScalarTower.of_algebraMap_smul
  intro a n
  change e.proj.hom (algebraMap k ↥e.E a) • n = algebraMap k ↥S a • n
  rw [e.proj.hom.commutes]

/-- The right E-action also extends the same scalar action of k. -/
theorem pushoutOppositeScalarTower (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) :
    letI := pushoutBaseModule N
    letI := e.pushoutModule N
    letI := e.pushoutOppositeModule N
    IsScalarTower k (↥e.E)ᵐᵒᵖ N.carrier := by
  let := pushoutBaseModule N
  let := e.pushoutModule N
  let := e.pushoutOppositeModule N
  apply IsScalarTower.of_algebraMap_smul
  intro a n
  change e.proj.hom ((RingEquiv.toOpposite ↥e.E).symm
    (algebraMap k (↥e.E)ᵐᵒᵖ a)) • n = algebraMap k ↥S a • n
  rw [MulOpposite.algebraMap_apply]
  change e.proj.hom (algebraMap k ↥e.E a) • n = algebraMap k ↥S a • n
  rw [e.proj.hom.commutes]

/-- The native trivial square-zero algebra over E with coefficients pulled back from S. -/
def pushoutAmbient (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    CommAlgCat.{u} k := by
  letI := pushoutBaseModule N
  letI := e.pushoutModule N
  letI := e.pushoutOppositeModule N
  letI := e.pushoutCentralScalar N
  letI := e.pushoutScalarTower N
  letI := e.pushoutOppositeScalarTower N
  exact CommAlgCat.of k (TrivSqZeroExt ↥e.E N.carrier)

/-- The ambient projection is the projection to E followed by E→S. -/
def pushoutAmbientProj (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    e.pushoutAmbient N ⟶ S := by
  letI := pushoutBaseModule N
  letI := e.pushoutModule N
  letI := e.pushoutOppositeModule N
  letI := e.pushoutCentralScalar N
  letI := e.pushoutScalarTower N
  letI := e.pushoutOppositeScalarTower N
  exact CommAlgCat.ofHom (e.proj.hom.comp (TrivSqZeroExt.fstHom k ↥e.E N.carrier))

/-- Projection of an ambient element uses its E-coordinate. -/
@[simp]
theorem pushoutAmbientProj_apply (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutAmbientProj N).hom x = e.proj.hom x.fst := rfl

/-- The original extension embeds into the ambient algebra in its first coordinate. -/
def pushoutAmbientInl (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    e.E ⟶ e.pushoutAmbient N := by
  letI := pushoutBaseModule N
  letI := e.pushoutModule N
  letI := e.pushoutOppositeModule N
  letI := e.pushoutCentralScalar N
  letI := e.pushoutScalarTower N
  letI := e.pushoutOppositeScalarTower N
  exact CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k ↥e.E N.carrier)

/-- The ambient inclusion has zero coefficient coordinate. -/
@[simp]
theorem pushoutAmbientInl_apply (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) (a : ↥e.E) :
    (e.pushoutAmbientInl N).hom a = TrivSqZeroExt.inl a := rfl

/-- The coefficient inclusion is k-linear for the restricted coefficient action. -/
def pushoutAmbientInr (e : FramedSquareZeroExtension S M) (N : ModuleCat.{u} ↥S) :
    letI := pushoutBaseModule N
    N.carrier →ₗ[k] ↥(e.pushoutAmbient N) := by
  letI := pushoutBaseModule N
  letI := e.pushoutModule N
  letI := e.pushoutOppositeModule N
  letI := e.pushoutCentralScalar N
  letI := e.pushoutScalarTower N
  letI := e.pushoutOppositeScalarTower N
  exact (TrivSqZeroExt.inrHom ↥e.E N.carrier).restrictScalars k

/-- Coefficients occupy the second coordinate of the ambient algebra. -/
@[simp]
theorem pushoutAmbientInr_apply (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) (n : N.carrier) :
    e.pushoutAmbientInr N n = TrivSqZeroExt.inr n := rfl

/-- Every base element lifts to the ambient algebra. -/
theorem pushoutAmbientProj_surjective (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) : Function.Surjective (e.pushoutAmbientProj N).hom := by
  intro s
  obtain ⟨a, ha⟩ := e.proj_surj s
  exact ⟨TrivSqZeroExt.inl a, ha⟩

/-- The first coordinate of an ambient kernel element is in the original kernel. -/
def pushoutAmbientKernelFst (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S)
    (x : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) : ↥e.ker :=
  ⟨x.val.fst, by rw [e.ker_eq]; exact x.property⟩

/-- The ambient projection kernel has the two actual framed coordinates M and N. -/
def pushoutAmbientKernelAddEquiv (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) :
    ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom) ≃+ M.carrier × N.carrier := by
  letI := e.kerMod
  refine
    { toFun := fun x => (e.kerIso (e.pushoutAmbientKernelFst N x), x.val.snd)
      invFun := fun p =>
        ⟨((e.kerIso.symm p.1).val, p.2), by
          change e.proj.hom (e.kerIso.symm p.1).val = 0
          exact RingHom.mem_ker.mp (e.ker_eq ▸ (e.kerIso.symm p.1).property)⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro x
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · change (e.kerIso.symm (e.kerIso (e.pushoutAmbientKernelFst N x))).val = x.val.fst
      rw [e.kerIso.symm_apply_apply]
      rfl
    · rfl
  · intro p
    apply Prod.ext
    · change e.kerIso (e.kerIso.symm p.1) = p.1
      exact e.kerIso.apply_symm_apply p.1
    · rfl
  · intro x y
    apply Prod.ext
    · change e.kerIso (e.pushoutAmbientKernelFst N x + e.pushoutAmbientKernelFst N y) = _
      exact e.kerIso.map_add _ _
    · rfl

/-- The first ambient kernel coordinate is its original framing; the second is literal. -/
@[simp]
theorem pushoutAmbientKernelAddEquiv_apply (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S)
    (x : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) :
    e.pushoutAmbientKernelAddEquiv N x =
      (e.kerIso (e.pushoutAmbientKernelFst N x), x.val.snd) := rfl

/-- The inverse coordinate map uses the original inverse framing and the given N-coordinate. -/
@[simp]
theorem pushoutAmbientKernelAddEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) (m : M.carrier) (n : N.carrier) :
    ((e.pushoutAmbientKernelAddEquiv N).symm (m, n)).val =
      ((e.kerIso.symm m).val, n) := rfl

/-- Addition of coefficient coordinates after applying the coefficient map. -/
def pushoutAmbientKernelSum (e : FramedSquareZeroExtension S M)
    {N : ModuleCat.{u} ↥S} (φ : M.carrier →ₗ[↥S] N.carrier) :
    ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom) →+ N.carrier where
  toFun x := φ (e.pushoutAmbientKernelAddEquiv N x).1 +
    (e.pushoutAmbientKernelAddEquiv N x).2
  map_zero' := by
    have hzero : e.pushoutAmbientKernelAddEquiv N 0 =
        (0 : M.carrier × N.carrier) := (e.pushoutAmbientKernelAddEquiv N).map_zero
    calc
      φ (e.pushoutAmbientKernelAddEquiv N 0).1 +
          (e.pushoutAmbientKernelAddEquiv N 0).2 = φ 0 + 0 :=
        congrArg (fun p : M.carrier × N.carrier => φ p.1 + p.2) hzero
      _ = 0 := by rw [φ.map_zero, add_zero]
  map_add' x y := by
    have hadd : e.pushoutAmbientKernelAddEquiv N (x + y) =
        e.pushoutAmbientKernelAddEquiv N x + e.pushoutAmbientKernelAddEquiv N y :=
      (e.pushoutAmbientKernelAddEquiv N).map_add x y
    have hfst : (e.pushoutAmbientKernelAddEquiv N (x + y)).1 =
        (e.pushoutAmbientKernelAddEquiv N x).1 + (e.pushoutAmbientKernelAddEquiv N y).1 :=
      congrArg (fun p : M.carrier × N.carrier => p.1) hadd
    have hsnd : (e.pushoutAmbientKernelAddEquiv N (x + y)).2 =
        (e.pushoutAmbientKernelAddEquiv N x).2 + (e.pushoutAmbientKernelAddEquiv N y).2 :=
      congrArg (fun p : M.carrier × N.carrier => p.2) hadd
    change φ (e.pushoutAmbientKernelAddEquiv N (x + y)).1 +
        (e.pushoutAmbientKernelAddEquiv N (x + y)).2 =
      (φ (e.pushoutAmbientKernelAddEquiv N x).1 + (e.pushoutAmbientKernelAddEquiv N x).2) +
        (φ (e.pushoutAmbientKernelAddEquiv N y).1 + (e.pushoutAmbientKernelAddEquiv N y).2)
    rw [hfst, hsnd, φ.map_add]
    exact add_add_add_comm _ _ _ _

/-- The total kernel coordinate has the sign φ(m)+n. -/
@[simp]
theorem pushoutAmbientKernelSum_apply (e : FramedSquareZeroExtension S M)
    {N : ModuleCat.{u} ↥S} (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) :
    e.pushoutAmbientKernelSum φ x =
      φ (e.kerIso (e.pushoutAmbientKernelFst N x)) + x.val.snd := rfl

/-- A pure coefficient is an actual element of the ambient projection kernel. -/
def pushoutAmbientKernelInr (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) (n : N.carrier) :
    ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom) :=
  ⟨TrivSqZeroExt.inr n, by change e.proj.hom 0 = 0; exact map_zero _⟩

/-- The total coordinate of a pure coefficient is that coefficient. -/
@[simp]
theorem pushoutAmbientKernelSum_inr (e : FramedSquareZeroExtension S M)
    {N : ModuleCat.{u} ↥S} (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    e.pushoutAmbientKernelSum φ (e.pushoutAmbientKernelInr N n) = n := by
  change φ (e.kerIso 0) + n = n
  rw [map_zero, map_zero, zero_add]

/-- Every new coefficient is attained by the total ambient kernel coordinate. -/
theorem pushoutAmbientKernelSum_surjective (e : FramedSquareZeroExtension S M)
    {N : ModuleCat.{u} ↥S} (φ : M.carrier →ₗ[↥S] N.carrier) :
    Function.Surjective (e.pushoutAmbientKernelSum φ) := by
  intro n
  exact ⟨e.pushoutAmbientKernelInr N n, e.pushoutAmbientKernelSum_inr φ n⟩

/-- Multiplication by any ambient element preserves the projection kernel. -/
theorem pushoutAmbient_mul_kernel_mem (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S) (a : ↥(e.pushoutAmbient N))
    (x : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) :
    a * x.val ∈ RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom := by
  change (e.pushoutAmbientProj N).hom (a * x.val) = 0
  have hx : (e.pushoutAmbientProj N).hom x.val = 0 := x.property
  rw [map_mul, hx, mul_zero]

/-- The total coordinate of an ambient multiple is scaled by its image in S. -/
theorem pushoutAmbientKernelSum_mul (e : FramedSquareZeroExtension S M)
    {N : ModuleCat.{u} ↥S} (φ : M.carrier →ₗ[↥S] N.carrier)
    (a : ↥(e.pushoutAmbient N))
    (x : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) :
    e.pushoutAmbientKernelSum φ
        ⟨a * x.val, e.pushoutAmbient_mul_kernel_mem N a x⟩ =
      (e.pushoutAmbientProj N).hom a • e.pushoutAmbientKernelSum φ x := by
  let := e.kerMod
  have hfst :
      e.kerIso (e.pushoutAmbientKernelFst N
        ⟨a * x.val, e.pushoutAmbient_mul_kernel_mem N a x⟩) =
      e.proj.hom a.fst • e.kerIso (e.pushoutAmbientKernelFst N x) := by
    rw [← e.kerIso.map_smul]
    congr 1
    apply Subtype.ext
    exact (e.smul_eq_lift_mul (e.proj.hom a.fst)
      (e.pushoutAmbientKernelFst N x) a.fst rfl).symm
  have hsnd : (a * x.val).snd = e.proj.hom a.fst • x.val.snd := by
    change e.proj.hom a.fst • x.val.snd + e.proj.hom x.val.fst • a.snd = _
    have hx : e.proj.hom x.val.fst = 0 := x.property
    rw [hx, zero_smul, add_zero]
  change φ (e.kerIso (e.pushoutAmbientKernelFst N
      ⟨a * x.val, e.pushoutAmbient_mul_kernel_mem N a x⟩)) + (a * x.val).snd =
    e.proj.hom a.fst • (φ (e.kerIso (e.pushoutAmbientKernelFst N x)) + x.val.snd)
  rw [hfst, φ.map_smul, hsnd, smul_add]

/-- Products of two ambient projection-kernel elements vanish. -/
theorem pushoutAmbientKernel_mul_eq_zero (e : FramedSquareZeroExtension S M)
    (N : ModuleCat.{u} ↥S)
    (x y : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) :
    x.val * y.val = 0 := by
  apply TrivSqZeroExt.ext
  · change x.val.fst * y.val.fst = 0
    have h := Ideal.mul_mem_mul (e.pushoutAmbientKernelFst N x).property
      (e.pushoutAmbientKernelFst N y).property
    rw [e.sqZero] at h
    exact Ideal.mem_bot.mp h
  · change e.proj.hom x.val.fst • y.val.snd + e.proj.hom y.val.fst • x.val.snd = 0
    have hx : e.proj.hom x.val.fst = 0 := x.property
    have hy : e.proj.hom y.val.fst = 0 := y.property
    rw [hx, hy, zero_smul, zero_smul, add_zero]

end CommAlgCat.FramedSquareZeroExtension
