/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Equivariant multiplication on ideal-power quotients

Let `R` be a commutative `k`-algebra and let a monoid `G` act on `R` by
`k`-algebra automorphisms. Multiplication on two stable submodules is an
intertwining map from their tensor representation to `R`.

For an ideal `I`, multiplication induces
`(I ^ a / I ^ (a + 1)) ⊗[k] (I ^ b / I ^ (b + 1)) → I ^ (a + b) / I ^ (a + b + 1)`.
The quotients here use the inverse image of each next ideal power under the
inclusion of the current power. The product sends the tensor of `[x]` and `[y]`
to `[x * y]`. If `I` is stable, this descended map intertwines the induced actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uG

namespace Representation.StableIdealPowerProducts

open scoped TensorProduct

variable {k : Type uK} [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]
  {G : Type uG} [Monoid G]

/-- The algebra action obtained from the linear maps of the automorphisms `α g`. -/
abbrev algebraAction (α : G →* (R ≃ₐ[k] R)) : Representation k G R :=
  (AlgEquiv.toLinearMapHom k R).comp α

/-- Multiplication of two stable submodules intertwines their tensor action with the algebra
 action. Its underlying linear map is `Submodule.mulMap`. -/
def mulMapIntertwining (α : G →* (R ≃ₐ[k] R))
    (M N : Subrepresentation (algebraAction α)) :
    Representation.IntertwiningMap (M.toRepresentation.tprod N.toRepresentation)
      (algebraAction α) where
  toLinearMap := Submodule.mulMap M.toSubmodule N.toSubmodule
  isIntertwining' g := by
    apply TensorProduct.ext
    intro x y
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      Submodule.mulMap_tmul]
    change α g (x : R) * α g (y : R) = α g ((x : R) * (y : R))
    exact ((α g).map_mul (x : R) (y : R)).symm

/-- On a pure tensor, the intertwining multiplication is the algebra product. -/
@[simp] theorem mulMapIntertwining_tmul (α : G →* (R ≃ₐ[k] R))
    (M N : Subrepresentation (algebraAction α)) (x : M) (y : N) :
    mulMapIntertwining α M N (x ⊗ₜ[k] y) = (x : R) * (y : R) :=
  Submodule.mulMap_tmul M.toSubmodule N.toSubmodule x y

section Powers

variable (k) (I : Ideal R)

/-- An ideal power viewed as a `k`-submodule of the algebra. -/
abbrev powerSubmodule (n : ℕ) : Submodule k R := (I ^ n).restrictScalars k

/-- The next ideal power, viewed inside the current ideal power. -/
def nextSubmodule (n : ℕ) : Submodule k (powerSubmodule k I n) :=
  ((I ^ (n + 1)).restrictScalars k).comap (powerSubmodule k I n).subtype

/-- The degree-`n` quotient `I ^ n / I ^ (n + 1)`. -/
abbrev gradedPiece (n : ℕ) := (powerSubmodule k I n) ⧸ nextSubmodule k I n

private theorem productSubmodule_le (a b : ℕ) :
    powerSubmodule k I a * powerSubmodule k I b ≤ powerSubmodule k I (a + b) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  change x * y ∈ I ^ (a + b)
  rw [Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul hx hy

/-- Multiplication of ideal powers, with codomain restricted to `I ^ (a + b)`. -/
def powerProduct (a b : ℕ) :
    powerSubmodule k I a ⊗[k] powerSubmodule k I b →ₗ[k] powerSubmodule k I (a + b) :=
  (Submodule.inclusion (by exact productSubmodule_le k I a b)).comp
    (Submodule.mulMap' (powerSubmodule k I a) (powerSubmodule k I b))

/-- The value in `R` of the product of two ideal-power elements is their multiplication in `R`. -/
@[simp] theorem powerProduct_tmul_val (a b : ℕ)
    (x : powerSubmodule k I a) (y : powerSubmodule k I b) :
    (powerProduct k I a b (x ⊗ₜ[k] y) : R) = (x : R) * (y : R) := by
  change (Submodule.mulMap' (powerSubmodule k I a) (powerSubmodule k I b)
    (x ⊗ₜ[k] y) : R) = (x : R) * (y : R)
  exact Submodule.val_mulMap'_tmul x y

/-- Inclusions of ideals commute with multiplication of their powers. -/
theorem powerProduct_inclusions (J : Ideal R) (hIJ : I ≤ J) (a b : ℕ) :
    (powerProduct k J a b).comp
        (TensorProduct.map
          (Submodule.inclusion
            (show powerSubmodule k I a ≤ powerSubmodule k J a from
              Ideal.pow_right_mono hIJ a))
          (Submodule.inclusion
            (show powerSubmodule k I b ≤ powerSubmodule k J b from
              Ideal.pow_right_mono hIJ b))) =
      (Submodule.inclusion
        (show powerSubmodule k I (a + b) ≤ powerSubmodule k J (a + b) from
          Ideal.pow_right_mono hIJ (a + b))).comp (powerProduct k I a b) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change Submodule.mulMap (powerSubmodule k J a) (powerSubmodule k J b)
      (TensorProduct.map
        (Submodule.inclusion (show powerSubmodule k I a ≤ powerSubmodule k J a from
          Ideal.pow_right_mono hIJ a))
        (Submodule.inclusion (show powerSubmodule k I b ≤ powerSubmodule k J b from
          Ideal.pow_right_mono hIJ b)) z) =
    Submodule.mulMap (powerSubmodule k I a) (powerSubmodule k I b) z
  exact congrArg (fun f => f z)
    (Submodule.mulMap_comp_map_inclusion
      (M := powerSubmodule k J a) (N := powerSubmodule k J b)
      (show powerSubmodule k I a ≤ powerSubmodule k J a from
        Ideal.pow_right_mono hIJ a)
      (show powerSubmodule k I b ≤ powerSubmodule k J b from
        Ideal.pow_right_mono hIJ b))

/-- The bilinear product followed by reduction modulo the next output ideal power. -/
def powerPairing (a b : ℕ) :
    powerSubmodule k I a →ₗ[k] powerSubmodule k I b →ₗ[k] gradedPiece k I (a + b) :=
  TensorProduct.curry ((nextSubmodule k I (a + b)).mkQ.comp (powerProduct k I a b))

private theorem next_left_le_kernel (a b : ℕ) :
    nextSubmodule k I a ≤ (powerPairing k I a b).ker := by
  intro x hx
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  change Submodule.Quotient.mk (powerProduct k I a b (x ⊗ₜ[k] y)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (powerProduct k I a b (x ⊗ₜ[k] y) : R) ∈ I ^ (a + b + 1)
  rw [powerProduct_tmul_val]
  change (x : R) ∈ I ^ (a + 1) at hx
  have h := Ideal.mul_mem_mul hx y.property
  rw [← Ideal.IsTwoSided.pow_add, Nat.add_right_comm a 1 b] at h
  exact h

private theorem next_right_le_kernel (a b : ℕ) :
    nextSubmodule k I b ≤ (powerPairing k I a b).flip.ker := by
  intro y hy
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro x
  change Submodule.Quotient.mk (powerProduct k I a b (x ⊗ₜ[k] y)) = 0
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (powerProduct k I a b (x ⊗ₜ[k] y) : R) ∈ I ^ (a + b + 1)
  rw [powerProduct_tmul_val]
  change (y : R) ∈ I ^ (b + 1) at hy
  have h := Ideal.mul_mem_mul x.property hy
  rw [← Ideal.IsTwoSided.pow_add, ← Nat.add_assoc] at h
  exact h

/-- Multiplication descends in both variables to the ideal-power quotients. -/
def gradedBilinear (a b : ℕ) :
    gradedPiece k I a →ₗ[k] gradedPiece k I b →ₗ[k] gradedPiece k I (a + b) :=
  (powerPairing k I a b).liftQ₂ (nextSubmodule k I a) (nextSubmodule k I b)
    (by exact next_left_le_kernel k I a b) (by exact next_right_le_kernel k I a b)

/-- The tensor product map induced by multiplication on the ideal-power quotients. -/
def gradedProduct (a b : ℕ) :
    gradedPiece k I a ⊗[k] gradedPiece k I b →ₗ[k] gradedPiece k I (a + b) :=
  TensorProduct.lift (gradedBilinear k I a b)

/-- Multiplication on quotient classes has the value `[x] ⊗ [y] ↦ [x * y]`. -/
@[simp] theorem gradedProduct_mk_tmul (a b : ℕ)
    (x : powerSubmodule k I a) (y : powerSubmodule k I b) :
    gradedProduct k I a b
        ((Submodule.Quotient.mk x) ⊗ₜ[k] (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk
        (⟨(x : R) * (y : R), by
          change (x : R) * (y : R) ∈ I ^ (a + b)
          rw [Ideal.IsTwoSided.pow_add]
          exact Ideal.mul_mem_mul x.property y.property⟩ : powerSubmodule k I (a + b)) := by
  change Submodule.Quotient.mk (powerProduct k I a b (x ⊗ₜ[k] y)) = _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact powerProduct_tmul_val k I a b x y

end Powers

section Equivariance

variable (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- Stability of an ideal under the action implies stability of every ideal power. -/
theorem stable_power (n : ℕ) (g : G) ⦃x : R⦄ (hx : x ∈ I ^ n) : α g x ∈ I ^ n := by
  have hmap : Ideal.map (α g).toRingHom I ≤ I :=
    Ideal.map_le_iff_le_comap.mpr (by intro y hy; exact hI g hy)
  have hpow : Ideal.map (α g).toRingHom (I ^ n) ≤ I ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap n
  exact hpow (Ideal.mem_map_of_mem (α g).toRingHom hx)

/-- The ideal power with the restricted algebra action. -/
def powerSubrepresentation (n : ℕ) : Subrepresentation (algebraAction α) where
  toSubmodule := powerSubmodule k I n
  apply_mem_toSubmodule g {x} hx := stable_power α I hI n g hx

/-- The next ideal power as a subrepresentation of the current power. -/
def nextSubrepresentation (n : ℕ) :
    Subrepresentation (powerSubrepresentation α I hI n).toRepresentation where
  toSubmodule := nextSubmodule k I n
  apply_mem_toSubmodule g {x} hx := by
    change α g (x : R) ∈ I ^ (n + 1)
    change (x : R) ∈ I ^ (n + 1) at hx
    exact stable_power α I hI (n + 1) g hx

/-- The induced action on `I ^ n / I ^ (n + 1)`. -/
abbrev gradedAction (n : ℕ) : Representation k G (gradedPiece k I n) :=
  (nextSubrepresentation α I hI n).quotient

/-- Multiplication of ideal-power quotient classes intertwines the induced tensor action. -/
def gradedProductIntertwining (a b : ℕ) :
    Representation.IntertwiningMap
      ((gradedAction α I hI a).tprod (gradedAction α I hI b))
      (gradedAction α I hI (a + b)) where
  toLinearMap := gradedProduct k I a b
  isIntertwining' g := by
    apply TensorProduct.ext
    intro x y
    refine Submodule.Quotient.induction_on x ?_
    intro x
    refine Submodule.Quotient.induction_on y ?_
    intro y
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      gradedAction, Subrepresentation.quotient_apply_mk, gradedProduct_mk_tmul]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change α g (x : R) * α g (y : R) = α g ((x : R) * (y : R))
    exact ((α g).map_mul (x : R) (y : R)).symm

end Equivariance

end Representation.StableIdealPowerProducts
