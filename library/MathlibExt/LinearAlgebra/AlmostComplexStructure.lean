/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Almost complex structures on real vector spaces

An *almost complex structure* (or linear complex structure) on a real vector space `V` is an
`ℝ`-linear endomorphism `J` with `J ∘ J = -1`. It makes `V` a complex vector space, with
`(a + b i) • v = a • v + b • J v`, and every complex vector space arises this way from
multiplication by `i`.

## Main definitions

* `AlmostComplexStructure V`: an `ℝ`-linear map `J : V →ₗ[ℝ] V` with `J (J v) = -v`, coerced to a
  function; `-J` is again one (the conjugate structure), and `J ↦ -J` is an involution
  (`InvolutiveNeg`).
* `AlmostComplexStructure.toLinearEquiv`: `J` as an element of `GL(V)`, with inverse `-J`.
* `AlmostComplexStructure.toAlgHom`: the `ℝ`-algebra homomorphism `ℂ →ₐ[ℝ] Module.End ℝ V`
  sending `i` to `J`, from Mathlib's `Complex.lift`.
* `AlmostComplexStructure.complexModule`: the `Module ℂ V` structure
  `(a + b i) • v = a • v + b • J v`, pulled back along `toAlgHom`. It is a `def`, not an
  instance, since `V` may carry other complex structures.
* `AlmostComplexStructure.ofComplexModule W`: multiplication by `i` on a complex vector space `W`
  whose complex structure extends its real one (`IsScalarTower ℝ ℂ W`; for a bare `Module ℂ W`
  this is Mathlib's restricted real structure).

## Main results

* `AlmostComplexStructure.eq_zero_of_apply_eq_smul`: `J` has no real eigenvalue.
* `AlmostComplexStructure.isScalarTower`: the complex structure extends the given real one.
* `AlmostComplexStructure.finrank_eq_two_mul` and `AlmostComplexStructure.even_finrank`: a
  finite-dimensional real vector space with an almost complex structure has real dimension
  `2 dim_ℂ V`, in particular even dimension (in infinite dimension both `finrank`s are `0`).
* `AlmostComplexStructure.complexModule_ofComplexModule`: the complex structure induced by
  multiplication by `i` on a complex vector space is the given one.
* `AlmostComplexStructure.complexModule_I_smul`,
  `AlmostComplexStructure.ofComplexModule_complexModule`: conversely, multiplication by `i` for
  `J.complexModule` is `J`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Section 1.2
  (almost complex structures on a real vector space).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

/-- An *almost complex structure* on a real vector space `V`: an `ℝ`-linear endomorphism `J` with
`J (J v) = -v` for all `v`. -/
structure AlmostComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying `ℝ`-linear endomorphism. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- The defining identity `J² = -1`. -/
  apply_apply' : ∀ v, toLinearMap (toLinearMap v) = -v

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)

instance : FunLike (AlmostComplexStructure V) V V where
  coe J := J.toLinearMap
  coe_injective J J' h := by
    cases J
    cases J'
    congr
    exact LinearMap.coe_injective h

instance : LinearMapClass (AlmostComplexStructure V) ℝ V V where
  map_add J := J.toLinearMap.map_add
  map_smulₛₗ J := J.toLinearMap.map_smul

@[simp]
theorem coe_toLinearMap : ⇑J.toLinearMap = J :=
  rfl

@[ext]
theorem ext {J J' : AlmostComplexStructure V} (h : ∀ v, J v = J' v) : J = J' :=
  DFunLike.ext _ _ h

/-- An almost complex structure squares to `-1`. -/
@[simp]
theorem apply_apply (v : V) : J (J v) = -v :=
  J.apply_apply' v

/-- An almost complex structure squares to `-1`, as linear maps. -/
theorem toLinearMap_comp_self : J.toLinearMap ∘ₗ J.toLinearMap = -LinearMap.id :=
  LinearMap.ext J.apply_apply

/-- The conjugate almost complex structure `-J`; conjugating twice gives `J` back. -/
instance : InvolutiveNeg (AlmostComplexStructure V) where
  neg J := ⟨-J.toLinearMap, fun v => by simp⟩
  neg_neg J := ext fun v => by
    change -(-(J v)) = J v
    rw [_root_.neg_neg]

@[simp]
theorem neg_apply (v : V) : (-J) v = -J v :=
  rfl

/-- An almost complex structure is a linear automorphism, with inverse `-J`. -/
def toLinearEquiv : V ≃ₗ[ℝ] V where
  __ := J.toLinearMap
  invFun v := -J v
  left_inv v := by simp
  right_inv v := by simp

@[simp]
theorem toLinearEquiv_apply (v : V) : J.toLinearEquiv v = J v :=
  rfl

@[simp]
theorem toLinearEquiv_symm_apply (v : V) : J.toLinearEquiv.symm v = -J v :=
  rfl

theorem bijective : Function.Bijective J :=
  J.toLinearEquiv.bijective

theorem injective : Function.Injective J :=
  J.bijective.injective

theorem surjective : Function.Surjective J :=
  J.bijective.surjective

/-- **An almost complex structure has no real eigenvalue**: if `J v = c • v` with `c` real, then
`v = 0`. -/
theorem eq_zero_of_apply_eq_smul {v : V} {c : ℝ} (hv : J v = c • v) : v = 0 := by
  have h : (c * c + 1) • v = 0 := by
    have h2 := J.apply_apply v
    rw [hv, map_smul, hv, smul_smul] at h2
    rw [add_smul, one_smul, h2, neg_add_cancel]
  exact (smul_eq_zero.mp h).resolve_left (by nlinarith)

/-- The `ℝ`-algebra homomorphism `ℂ →ₐ[ℝ] Module.End ℝ V` sending `i` to `J`, given by Mathlib's
`Complex.lift` (the universal property of `ℂ` for an element squaring to `-1`):
`a + b i ↦ a • id + b • J`. -/
def toAlgHom : ℂ →ₐ[ℝ] Module.End ℝ V :=
  Complex.lift ⟨J.toLinearMap, J.toLinearMap_comp_self⟩

theorem toAlgHom_apply (z : ℂ) (v : V) : J.toAlgHom z v = z.re • v + z.im • J v :=
  rfl

@[simp]
theorem toAlgHom_I : J.toAlgHom Complex.I = J.toLinearMap :=
  Complex.liftAux_apply_I _ J.toLinearMap_comp_self

/-- **An almost complex structure makes `V` a complex vector space**, with
`(a + b i) • v = a • v + b • J v`: the module structure pulled back along `J.toAlgHom`. This is a
`def`, not an instance. Under `letI := J.complexModule`, results that need the complex structure
to extend the real one (`IsScalarTower ℝ ℂ V`) need `J.isScalarTower` as well. -/
@[instance_reducible]
def complexModule : Module ℂ V :=
  Module.compHom V J.toAlgHom.toRingHom

/-- The scalar multiplication of `J.complexModule`: `(a + b i) • v = a • v + b • J v`. -/
theorem complexModule_smul (z : ℂ) (v : V) :
    (letI := J.complexModule; z • v) = z.re • v + z.im • J v :=
  rfl

/-- Multiplication by `i` for `J.complexModule` is `J`. -/
@[simp]
theorem complexModule_I_smul (v : V) : (letI := J.complexModule; Complex.I • v) = J v := by
  rw [complexModule_smul]
  simp

/-- Real scalars act on `J.complexModule` as on `V`. -/
@[simp]
theorem complexModule_ofReal_smul (r : ℝ) (v : V) :
    (letI := J.complexModule; (r : ℂ) • v) = r • v := by
  rw [complexModule_smul]
  simp

/-- The complex structure `J.complexModule` extends the real structure of `V`. -/
theorem isScalarTower : letI := J.complexModule; IsScalarTower ℝ ℂ V := by
  let := J.complexModule
  refine ⟨fun r z v => ?_⟩
  change J.toAlgHom (r • z) v = r • J.toAlgHom z v
  rw [map_smul]
  rfl

/-- **The real dimension is twice the complex dimension**: for an almost complex structure `J` on
`V`, `dim_ℝ V = 2 dim_ℂ V`, where `V` is a complex vector space through `J.complexModule`. In
infinite dimension, both `Module.finrank` values are zero by convention. -/
theorem finrank_eq_two_mul :
    Module.finrank ℝ V = 2 * (letI := J.complexModule; Module.finrank ℂ V) := by
  let := J.complexModule
  have := J.isScalarTower
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

include J in
/-- **A finite-dimensional real vector space with an almost complex structure has even
dimension.** (For infinite-dimensional `V`, `finrank ℝ V = 0`.) -/
theorem even_finrank : Even (Module.finrank ℝ V) := by
  rw [J.finrank_eq_two_mul]
  exact even_two_mul _

section ofComplexModule

variable (W : Type*) [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]

/-- The almost complex structure of a complex vector space whose complex structure extends its real
one: multiplication by `i`. For a bare `Module ℂ W`, Mathlib's restricted real structure
`Module.complexToReal W` satisfies `IsScalarTower ℝ ℂ W`. -/
def ofComplexModule : AlmostComplexStructure W where
  toLinearMap := (LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ
  apply_apply' w := by simp [smul_smul]

variable {W}

@[simp]
theorem ofComplexModule_apply (w : W) : ofComplexModule W w = Complex.I • w :=
  rfl

/-- **Multiplication by `i` recovers the complex structure**: the complex structure induced by the
almost complex structure `w ↦ i • w` of a complex vector space is the given one. -/
theorem complexModule_ofComplexModule : (ofComplexModule W).complexModule = ‹Module ℂ W› := by
  ext z w
  change z.re • w + z.im • (Complex.I • w) = z • w
  rw [← smul_assoc, ← algebraMap_smul ℂ z.re w, ← add_smul]
  congr 1
  simpa [Algebra.algebraMap_eq_smul_one, mul_comm] using Complex.re_add_im z

end ofComplexModule

/-- **An almost complex structure is multiplication by `i`** for the complex structure it
induces. -/
theorem ofComplexModule_complexModule :
    (letI := J.complexModule; haveI := J.isScalarTower; ofComplexModule V) = J := by
  let := J.complexModule
  have := J.isScalarTower
  ext v
  exact J.complexModule_I_smul v

end AlmostComplexStructure
