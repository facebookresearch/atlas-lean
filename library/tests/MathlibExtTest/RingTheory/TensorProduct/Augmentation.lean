/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.TensorProduct.Augmentation
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for augmentations of tensor products

The generic examples keep independent universes and only commutative-ring hypotheses. The
concrete examples use the dual numbers `D = ℚ[ε]` with augmentation `a + b ε ↦ a`: the kernel of
the tensor augmentation of `D ⊗[ℚ] D` has vanishing cube but not square, the hypothesis that the
target is reduced is needed to factor maps through `augmentRight`, and units of `D` are detected by
the augmentation. Unit detection also applies to `ℚ⟦X⟧`, whose augmentation kernel `(X)` lies in
the Jacobson radical without being nil.
-/

open scoped TensorProduct

namespace MathlibExtTest.RingTheory.TensorProduct.Augmentation

open Algebra.TensorProduct

section Generic

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

example (r : R) : εA (algebraMap R A r) = r := AlgHom.leftInverse_algebraMap εA r

example : Function.Surjective εA := (AlgHom.leftInverse_algebraMap εA).surjective

example : (RingHom.ker εA.toRingHom).IsAugmentation R := AlgHom.isAugmentation_ker εA

example (a : A) (b : B) : augmentRight (A := A) εB (a ⊗ₜ[R] b) = εB b • a :=
  augmentRight_tmul εB a b

example (a : A) (b : B) : augmentLeft (B := B) εA (a ⊗ₜ[R] b) = εA a • b :=
  augmentLeft_tmul εA a b

example : (augmentRight (A := A) εB).comp includeLeft = AlgHom.id R A :=
  augmentRight_comp_includeLeft εB

example : (augmentLeft (B := B) εA).comp includeRight = AlgHom.id R B :=
  augmentLeft_comp_includeRight εA

example : productMap εA εB = εA.comp (augmentRight εB) := productMap_eq_comp_augmentRight εA εB

example : productMap εA εB = εB.comp (augmentLeft εA) := productMap_eq_comp_augmentLeft εA εB

example : RingHom.ker (productMap εA εB).toRingHom =
    (RingHom.ker εA.toRingHom).map (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom ⊔
      (RingHom.ker εB.toRingHom).map (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom :=
  productMap_ker εA εB

example : RingHom.ker (augmentRight (A := A) εB).toRingHom =
    (RingHom.ker εB.toRingHom).map (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom :=
  augmentRight_ker εB

example (d : ℕ) :
    (RingHom.ker (productMap εA εB).toRingHom ^ d).comap (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom =
      RingHom.ker εA.toRingHom ^ d :=
  comap_includeLeft_ker_productMap_pow εA εB d

example (d : ℕ) :
    (RingHom.ker (productMap εA εB).toRingHom ^ d).comap (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom =
      RingHom.ker εB.toRingHom ^ d :=
  comap_includeRight_ker_productMap_pow εA εB d

example {m n : ℕ} (hA : RingHom.ker εA.toRingHom ^ (m + 1) = ⊥) (hB : RingHom.ker εB.toRingHom ^ (n + 1) = ⊥) :
    RingHom.ker (productMap εA εB).toRingHom ^ (m + n + 1) = ⊥ :=
  productMap_ker_pow_eq_bot εA εB hA hB

example {d : ℕ} (h : RingHom.ker εB.toRingHom ^ d = ⊥) : RingHom.ker (augmentRight (A := A) εB).toRingHom ^ d = ⊥ :=
  augmentRight_ker_pow_eq_bot εB h

/-- The ideal lemmas for ring maps over a semiring of scalars. -/
example {S P Q : Type*} [Semiring S] [CommSemiring P] [CommSemiring Q] (εP : P →+* S)
    (εQ : Q →+* S) (f : P →+* Q) (h : ∀ a, εQ (f a) = εP a) (d : ℕ) :
    (RingHom.ker εP ^ d).map f ≤ RingHom.ker εQ ^ d :=
  Ideal.map_ker_pow_le_ker_pow εP εQ f h d

example {S P Q : Type*} [Semiring S] [CommSemiring P] [CommSemiring Q] (εP : P →+* S)
    (εQ : Q →+* S) (f : P →+* Q) (g : Q →+* P) (hf : ∀ a, εQ (f a) = εP a)
    (hg : ∀ b, εP (g b) = εQ b) (hgf : ∀ a, g (f a) = a) (d : ℕ) :
    (RingHom.ker εQ ^ d).comap f = RingHom.ker εP ^ d :=
  Ideal.comap_ker_pow_eq_of_retraction εP εQ f g hf hg hgf d

end Generic

/-- The dual numbers `ℚ[ε]`. -/
abbrev D : Type := DualNumber ℚ

/-- The augmentation `a + b ε ↦ a` of the dual numbers. -/
noncomputable abbrev εD : D →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ

theorem ker_εD_sq : RingHom.ker εD.toRingHom ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ℚ ℚ

theorem ker_εD_le_nilradical : RingHom.ker εD.toRingHom ≤ nilradical D := by
  intro x hx
  have h : x ^ 2 ∈ RingHom.ker εD.toRingHom ^ 2 := Ideal.pow_mem_pow hx 2
  rw [ker_εD_sq, Ideal.mem_bot] at h
  exact mem_nilradical.mpr ⟨2, h⟩

theorem eps_mem_ker : (DualNumber.eps : D) ∈ RingHom.ker εD.toRingHom := by
  simp [RingHom.mem_ker, DualNumber.fst_eps]

theorem eps_ne_zero : (DualNumber.eps : D) ≠ 0 := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  simp [DualNumber.snd_eps] at h'

example : (RingHom.ker εD.toRingHom).IsAugmentation ℚ := AlgHom.isAugmentation_ker εD

example : εD (algebraMap ℚ D 3) = 3 := AlgHom.leftInverse_algebraMap εD 3

/-- Doubling the dual coordinate preserves the augmentation, hence every power of its kernel. -/
example : (RingHom.ker εD.toRingHom ^ 2).map
      (TrivSqZeroExt.map ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) : D →ₐ[ℚ] D).toRingHom ≤
    RingHom.ker εD.toRingHom ^ 2 :=
  Ideal.map_ker_pow_le_ker_pow εD.toRingHom εD.toRingHom
    (TrivSqZeroExt.map ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) : D →ₐ[ℚ] D).toRingHom
    (fun x ↦ TrivSqZeroExt.fst_map _ x) 2

example : augmentRight (A := D) εD (DualNumber.eps ⊗ₜ[ℚ] (TrivSqZeroExt.inl 3 + DualNumber.eps)) =
    (3 : ℚ) • DualNumber.eps := by
  simp [DualNumber.fst_eps]

example : augmentLeft (B := D) εD ((TrivSqZeroExt.inl 5 + DualNumber.eps) ⊗ₜ[ℚ] DualNumber.eps) =
    (5 : ℚ) • DualNumber.eps := by
  simp [DualNumber.fst_eps]

/-- The linear functional `x ⊗ y ↦ x.snd * y.snd`, which detects `ε ⊗ ε`. -/
noncomputable def detectMixed : D ⊗[ℚ] D →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (_root_.TensorProduct.map (TrivSqZeroExt.sndHom ℚ ℚ) (TrivSqZeroExt.sndHom ℚ ℚ))

theorem detectMixed_eps : detectMixed (DualNumber.eps ⊗ₜ[ℚ] DualNumber.eps) = 1 := by
  simp [detectMixed, DualNumber.snd_eps]

theorem eps_tmul_eps_ne_zero : (DualNumber.eps ⊗ₜ[ℚ] DualNumber.eps : D ⊗[ℚ] D) ≠ 0 := by
  intro h
  have h' := congrArg detectMixed h
  rw [detectMixed_eps, map_zero] at h'
  exact one_ne_zero h'

theorem eps_tmul_one_mem_ker :
    (DualNumber.eps ⊗ₜ[ℚ] (1 : D) : D ⊗[ℚ] D) ∈ RingHom.ker (productMap εD εD).toRingHom := by
  rw [productMap_ker]
  exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ eps_mem_ker)

theorem one_tmul_eps_mem_ker :
    ((1 : D) ⊗ₜ[ℚ] DualNumber.eps : D ⊗[ℚ] D) ∈ RingHom.ker (productMap εD εD).toRingHom := by
  rw [productMap_ker]
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ eps_mem_ker)

/-- The bound `1 + 1 + 1 = 3` for the augmentation ideal of `D ⊗[ℚ] D` is attained: the square
of the ideal contains the nonzero element `ε ⊗ ε`, while its cube vanishes. -/
example : RingHom.ker (productMap εD εD).toRingHom ^ (1 + 1 + 1) = ⊥ :=
  productMap_ker_pow_eq_bot εD εD ker_εD_sq ker_εD_sq

example : RingHom.ker (productMap εD εD).toRingHom ^ 2 ≠ ⊥ := by
  intro h
  have hsq : RingHom.ker (productMap εD εD).toRingHom ^ 2 =
      RingHom.ker (productMap εD εD).toRingHom * RingHom.ker (productMap εD εD).toRingHom := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
  have hmem := Ideal.mul_mem_mul eps_tmul_one_mem_ker one_tmul_eps_mem_ker
  rw [← hsq, tmul_mul_tmul, mul_one, one_mul, h, Ideal.mem_bot] at hmem
  exact eps_tmul_eps_ne_zero hmem

/-- `ε ⊗ 1` lies in the augmentation ideal of `D ⊗[ℚ] D` but not in its square. -/
example : (includeLeft : D →ₐ[ℚ] D ⊗[ℚ] D) DualNumber.eps ∈
      RingHom.ker (productMap εD εD).toRingHom ^ 1 ∧
    (includeLeft : D →ₐ[ℚ] D ⊗[ℚ] D) DualNumber.eps ∉
      RingHom.ker (productMap εD εD).toRingHom ^ 2 := by
  rw [includeLeft_mem_ker_productMap_pow_iff, includeLeft_mem_ker_productMap_pow_iff, pow_one,
    ker_εD_sq, Ideal.mem_bot]
  exact ⟨eps_mem_ker, eps_ne_zero⟩

example : (includeRight : D →ₐ[ℚ] D ⊗[ℚ] D) DualNumber.eps ∉
    RingHom.ker (productMap εD εD).toRingHom ^ 2 := by
  rw [includeRight_mem_ker_productMap_pow_iff, ker_εD_sq, Ideal.mem_bot]
  exact eps_ne_zero

example : RingHom.ker (augmentRight (A := D) εD).toRingHom ^ 2 = ⊥ :=
  augmentRight_ker_pow_eq_bot εD ker_εD_sq

/-- Every algebra map `D ⊗[ℚ] D → ℚ` kills `1 ⊗ ε`, since `ℚ` is reduced. -/
example (f : D ⊗[ℚ] D →ₐ[ℚ] ℚ) : f ((1 : D) ⊗ₜ[ℚ] DualNumber.eps) = 0 := by
  rw [algHom_eq_comp_augmentRight_of_isReduced εD ker_εD_le_nilradical f]
  simp [DualNumber.fst_eps]

/-- Reducedness of the target is needed: `augmentLeft εD : D ⊗[ℚ] D → D` does not factor through
`augmentRight εD`, as it sends `1 ⊗ ε` to `ε ≠ 0`. -/
example : augmentLeft (B := D) εD ≠
    ((augmentLeft (B := D) εD).comp includeLeft).comp (augmentRight εD) := by
  intro h
  have h' := DFunLike.congr_fun h ((1 : D) ⊗ₜ[ℚ] DualNumber.eps)
  simp [DualNumber.fst_eps] at h'
  exact eps_ne_zero h'

/-- A nil augmentation kernel lies in the Jacobson radical. -/
theorem ker_εD_le_jacobson : RingHom.ker εD.toRingHom ≤ Ring.jacobson D :=
  ker_εD_le_nilradical.trans (nilradical_le_jacobson D)

example : IsUnit (TrivSqZeroExt.inl 3 + DualNumber.eps : D) :=
  (AlgHom.isUnit_iff_apply_ne_zero_of_ker_le_jacobson εD ker_εD_le_jacobson _).mpr
    (by simp [DualNumber.fst_eps])

example : ¬ IsUnit (DualNumber.eps : D) := fun h ↦
  (AlgHom.isUnit_iff_apply_ne_zero_of_ker_le_jacobson εD ker_εD_le_jacobson _).mp h
    (by simp [DualNumber.fst_eps])

/-- The augmentation `φ ↦ φ 0` of `ℚ⟦X⟧`. -/
noncomputable abbrev εP : PowerSeries ℚ →ₐ[ℚ] ℚ := (PowerSeries.constantCoeff (R := ℚ)).toRatAlgHom

/-- The kernel of `εP` lies in the Jacobson radical of `ℚ⟦X⟧`, as `εP` reflects units. -/
theorem ker_εP_le_jacobson : RingHom.ker εP.toRingHom ≤ Ring.jacobson (PowerSeries ℚ) := by
  have : IsLocalHom (PowerSeries.constantCoeff (R := ℚ)) :=
    ⟨fun _ h ↦ PowerSeries.isUnit_iff_constantCoeff.mpr h⟩
  exact RingHom.ker_le_jacobson_of_isLocalHom (PowerSeries.constantCoeff (R := ℚ))

/-- The kernel of `εP` is not nil: it contains `X`, which is not nilpotent. -/
example : PowerSeries.X ∈ RingHom.ker εP.toRingHom ∧ ¬ IsNilpotent (PowerSeries.X : PowerSeries ℚ) :=
  ⟨by simp, fun h ↦ PowerSeries.X_ne_zero (h.eq_zero)⟩

example : IsUnit (1 + PowerSeries.X : PowerSeries ℚ) :=
  (AlgHom.isUnit_iff_apply_ne_zero_of_ker_le_jacobson εP ker_εP_le_jacobson _).mpr (by simp)

end MathlibExtTest.RingTheory.TensorProduct.Augmentation
