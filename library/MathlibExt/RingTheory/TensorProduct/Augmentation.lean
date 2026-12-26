/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Ideal.IsAugmentation
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Augmentations of tensor products of algebras

Let `R` be a commutative ring and let `εA : A →ₐ[R] R` and `εB : B →ₐ[R] R` be augmentations
(algebra maps to `R`) of commutative `R`-algebras. Then `A ⊗[R] B` is augmented by
`Algebra.TensorProduct.productMap εA εB`, which sends `a ⊗ₜ b` to `εA a * εB b`.

* `AlgHom.leftInverse_algebraMap`: an augmentation `ε` satisfies `ε (algebraMap R A r) = r`, so it
  is surjective.
* `AlgHom.isAugmentation_ker`: the kernel of an augmentation is an augmentation ideal in the sense
  of `Ideal.IsAugmentation`.
* `Algebra.TensorProduct.productMap_ker`: the kernel of `productMap εA εB` is the sum of the images
  of `ker εA` and `ker εB` under `includeLeft` and `includeRight`.
* `Algebra.TensorProduct.productMap_ker_pow_eq_bot`: if `ker εA ^ (m + 1) = ⊥` and
  `ker εB ^ (n + 1) = ⊥`, then `ker (productMap εA εB) ^ (m + n + 1) = ⊥`.
* `Algebra.TensorProduct.augmentRight` and `Algebra.TensorProduct.augmentLeft` augment one tensor
  factor and keep the other. They retract the tensor inclusions, which therefore preserve and
  reflect every power of the augmentation ideals.
* `Algebra.TensorProduct.algHom_eq_comp_augmentRight_of_isReduced`: an algebra map from
  `A ⊗[R] W` to a reduced algebra is determined by its restriction to `A` when the augmentation
  kernel of `W` consists of nilpotent elements.
* `AlgHom.isUnit_iff_apply_ne_zero_of_ker_le_jacobson`: over a field, an element of an algebra
  whose augmentation kernel lies in the Jacobson radical, for example in the nilradical, is a unit
  if and only if its augmentation is nonzero.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace AlgHom

/-- An algebra map `ε : A →ₐ[R] R` to the base ring is a left inverse of `algebraMap R A`:
`ε (algebraMap R A r) = r` for every `r : R`. -/
theorem leftInverse_algebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (ε : A →ₐ[R] R) : Function.LeftInverse ε (algebraMap R A) :=
  ε.commutes

/-- The kernel of an algebra map `ε : A →ₐ[R] R` to the base ring is an augmentation ideal in
the sense of `Ideal.IsAugmentation R`: the `R`-submodules `1 = R • 1` and `ker ε` of `A` are
complements. -/
theorem isAugmentation_ker {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ε : A →ₐ[R] R) : (RingHom.ker ε.toRingHom).IsAugmentation R := by
  rw [Ideal.isAugmentation_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hker
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    have hr : r = 0 := by simpa using hker
    simp [hr]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    exact Submodule.mem_sup.mpr ⟨algebraMap R A (ε x), Submodule.mem_one.mpr ⟨ε x, rfl⟩,
      x - algebraMap R A (ε x), by simp, by simp⟩

end AlgHom

namespace Ideal

variable {R A B F G H K : Type*} [Semiring R] [CommSemiring A] [CommSemiring B]
  [FunLike F A R] [RingHomClass F A R] [FunLike G B R] [RingHomClass G B R]
  [FunLike H A B] [RingHomClass H A B] [FunLike K B A] [RingHomClass K B A]

/-- If a ring map `f : A → B` satisfies `εB (f a) = εA a` for ring maps `εA : A → R` and
`εB : B → R`, then `f` maps the `d`-th power of `ker εA` into the `d`-th power of `ker εB`:
`(ker εA ^ d).map f ≤ ker εB ^ d`. -/
theorem map_ker_pow_le_ker_pow (εA : F) (εB : G) (f : H) (h : ∀ a, εB (f a) = εA a) (d : ℕ) :
    (RingHom.ker (εA : A →+* R) ^ d).map (f : A →+* B) ≤ RingHom.ker (εB : B →+* R) ^ d := by
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, RingHom.mem_ker]
  change εB (f a) = 0
  rw [h]
  exact RingHom.mem_ker.mp ha

/-- Let ring maps `f : A → B` and `g : B → A` satisfy `εB (f a) = εA a`, `εA (g b) = εB b` and
`g (f a) = a` for ring maps `εA : A → R` and `εB : B → R`. Then
`(ker εB ^ d).comap f = ker εA ^ d` for every `d`. -/
theorem comap_ker_pow_eq_of_retraction (εA : F) (εB : G) (f : H) (g : K)
    (hf : ∀ a, εB (f a) = εA a) (hg : ∀ b, εA (g b) = εB b) (hgf : ∀ a, g (f a) = a) (d : ℕ) :
    (RingHom.ker (εB : B →+* R) ^ d).comap (f : A →+* B) = RingHom.ker (εA : A →+* R) ^ d := by
  apply le_antisymm
  · intro x hx
    have hgfx : g (f x) ∈ RingHom.ker (εA : A →+* R) ^ d :=
      map_ker_pow_le_ker_pow εB εA g hg d
        (Ideal.mem_map_of_mem (g : B →+* A) (Ideal.mem_comap.mp hx))
    rwa [hgf] at hgfx
  · rw [← Ideal.map_le_iff_le_comap]
    exact map_ker_pow_le_ker_pow εA εB f hf d

end Ideal

namespace Algebra.TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Augmenting the right factor: for `ε : B →ₐ[R] R`, the algebra map `A ⊗[R] B →ₐ[R] A`
defined as `(rid R R A).comp (map (AlgHom.id R A) ε)`; it sends `a ⊗ₜ b` to `ε b • a`. -/
def augmentRight (ε : B →ₐ[R] R) : A ⊗[R] B →ₐ[R] A :=
  (Algebra.TensorProduct.rid R R A).toAlgHom.comp (map (AlgHom.id R A) ε)

/-- Augmenting the left factor: for `ε : A →ₐ[R] R`, the algebra map `A ⊗[R] B →ₐ[R] B`
defined as `(lid R B).comp (map ε (AlgHom.id R B))`; it sends `a ⊗ₜ b` to `ε a • b`. -/
def augmentLeft (ε : A →ₐ[R] R) : A ⊗[R] B →ₐ[R] B :=
  (Algebra.TensorProduct.lid R B).toAlgHom.comp (map ε (AlgHom.id R B))

/-- `augmentRight ε (a ⊗ₜ b) = ε b • a`. -/
@[simp]
theorem augmentRight_tmul (ε : B →ₐ[R] R) (a : A) (b : B) :
    augmentRight ε (a ⊗ₜ[R] b) = ε b • a := by
  simp [augmentRight]

/-- `augmentLeft ε (a ⊗ₜ b) = ε a • b`. -/
@[simp]
theorem augmentLeft_tmul (ε : A →ₐ[R] R) (a : A) (b : B) :
    augmentLeft ε (a ⊗ₜ[R] b) = ε a • b := by
  simp [augmentLeft]

/-- `augmentRight ε` retracts the left inclusion: `(augmentRight ε).comp includeLeft` is the
identity of `A`. -/
@[simp]
theorem augmentRight_comp_includeLeft (ε : B →ₐ[R] R) :
    (augmentRight (A := A) ε).comp includeLeft = AlgHom.id R A := by
  ext a
  simp

/-- `augmentLeft ε` retracts the right inclusion: `(augmentLeft ε).comp includeRight` is the
identity of `B`. -/
@[simp]
theorem augmentLeft_comp_includeRight (ε : A →ₐ[R] R) :
    (augmentLeft (B := B) ε).comp includeRight = AlgHom.id R B := by
  ext b
  simp

/-- The tensor augmentation factors through augmenting the right factor:
`productMap εA εB = εA.comp (augmentRight εB)`. -/
theorem productMap_eq_comp_augmentRight (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    productMap εA εB = εA.comp (augmentRight εB) := by
  apply ext'
  intro a b
  simp [mul_comm]

/-- The tensor augmentation factors through augmenting the left factor:
`productMap εA εB = εB.comp (augmentLeft εA)`. -/
theorem productMap_eq_comp_augmentLeft (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    productMap εA εB = εB.comp (augmentLeft εA) := by
  apply ext'
  intro a b
  simp

/-- The kernel of the tensor augmentation `productMap εA εB` of augmentations
`εA : A →ₐ[R] R` and `εB : B →ₐ[R] R` is
`(ker εA).map includeLeft ⊔ (ker εB).map includeRight`. -/
theorem productMap_ker (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) :
    RingHom.ker (productMap εA εB).toRingHom =
      (RingHom.ker εA.toRingHom).map (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom ⊔
        (RingHom.ker εB.toRingHom).map (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom := by
  have hlmul : Function.Injective (lmul' R : R ⊗[R] R →ₐ[R] R) := (lmulEquiv R R).injective
  rw [productMap_eq_comp_map]
  change RingHom.ker ((lmul' R : R ⊗[R] R →ₐ[R] R).toRingHom.comp
    (map εA εB).toRingHom) = _
  rw [RingHom.ker_comp_of_injective _ (f := (lmul' R : R ⊗[R] R →ₐ[R] R).toRingHom) hlmul]
  exact map_ker εA εB (AlgHom.leftInverse_algebraMap εA).surjective
    (AlgHom.leftInverse_algebraMap εB).surjective

/-- The kernel of `augmentRight ε : A ⊗[R] B →ₐ[R] A` for `ε : B →ₐ[R] R` is
`(ker ε).map includeRight`. -/
theorem augmentRight_ker (ε : B →ₐ[R] R) :
    RingHom.ker (augmentRight (A := A) ε).toRingHom =
      (RingHom.ker ε.toRingHom).map (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom := by
  let rid := (Algebra.TensorProduct.rid R R A).toAlgHom
  change RingHom.ker (rid.toRingHom.comp (map (AlgHom.id R A) ε).toRingHom) = _
  rw [RingHom.ker_comp_of_injective _ (f := rid.toRingHom)
    (Algebra.TensorProduct.rid R R A).injective]
  exact lTensor_ker ε (AlgHom.leftInverse_algebraMap ε).surjective

/-- If `ker ε ^ d = ⊥` for `ε : B →ₐ[R] R`, then `ker (augmentRight ε) ^ d = ⊥` in
`A ⊗[R] B`, for every commutative `R`-algebra `A`. -/
theorem augmentRight_ker_pow_eq_bot (ε : B →ₐ[R] R) {d : ℕ} (h : RingHom.ker ε.toRingHom ^ d = ⊥) :
    RingHom.ker (augmentRight (A := A) ε).toRingHom ^ d = ⊥ := by
  rw [augmentRight_ker, ← Ideal.map_pow, h, Ideal.map_bot]

/-- `includeLeft` preserves and reflects every power of the augmentation ideal: for
`εA : A →ₐ[R] R` and `εB : B →ₐ[R] R`,
`(ker (productMap εA εB) ^ d).comap includeLeft = ker εA ^ d`. -/
theorem comap_includeLeft_ker_productMap_pow (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) (d : ℕ) :
    (RingHom.ker (productMap εA εB).toRingHom ^ d).comap (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom =
      RingHom.ker εA.toRingHom ^ d :=
  Ideal.comap_ker_pow_eq_of_retraction εA (productMap εA εB) (includeLeft : A →ₐ[R] A ⊗[R] B)
    (augmentRight εB) (DFunLike.congr_fun (productMap_left εA εB))
    (DFunLike.congr_fun (productMap_eq_comp_augmentRight εA εB).symm)
    (DFunLike.congr_fun (augmentRight_comp_includeLeft εB)) d

/-- `includeRight` preserves and reflects every power of the augmentation ideal: for
`εA : A →ₐ[R] R` and `εB : B →ₐ[R] R`,
`(ker (productMap εA εB) ^ d).comap includeRight = ker εB ^ d`. -/
theorem comap_includeRight_ker_productMap_pow (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) (d : ℕ) :
    (RingHom.ker (productMap εA εB).toRingHom ^ d).comap (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom =
      RingHom.ker εB.toRingHom ^ d :=
  Ideal.comap_ker_pow_eq_of_retraction εB (productMap εA εB) (includeRight : B →ₐ[R] A ⊗[R] B)
    (augmentLeft εA) (DFunLike.congr_fun (productMap_right εA εB))
    (DFunLike.congr_fun (productMap_eq_comp_augmentLeft εA εB).symm)
    (DFunLike.congr_fun (augmentLeft_comp_includeRight εA)) d

/-- For `a : A`, `a ⊗ₜ 1 ∈ ker (productMap εA εB) ^ d` if and only if `a ∈ ker εA ^ d`. -/
theorem includeLeft_mem_ker_productMap_pow_iff (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) (d : ℕ)
    (a : A) :
    (includeLeft : A →ₐ[R] A ⊗[R] B) a ∈ RingHom.ker (productMap εA εB).toRingHom ^ d ↔
      a ∈ RingHom.ker εA.toRingHom ^ d := by
  change (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom a ∈
    RingHom.ker (productMap εA εB).toRingHom ^ d ↔ _
  rw [← Ideal.mem_comap, comap_includeLeft_ker_productMap_pow]

/-- For `b : B`, `1 ⊗ₜ b ∈ ker (productMap εA εB) ^ d` if and only if `b ∈ ker εB ^ d`. -/
theorem includeRight_mem_ker_productMap_pow_iff (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) (d : ℕ)
    (b : B) :
    (includeRight : B →ₐ[R] A ⊗[R] B) b ∈ RingHom.ker (productMap εA εB).toRingHom ^ d ↔
      b ∈ RingHom.ker εB.toRingHom ^ d := by
  change (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom b ∈
    RingHom.ker (productMap εA εB).toRingHom ^ d ↔ _
  rw [← Ideal.mem_comap, comap_includeRight_ker_productMap_pow]

/-- Nilpotence bounds add along tensor products: if `ker εA ^ (m + 1) = ⊥` and
`ker εB ^ (n + 1) = ⊥`, then `ker (productMap εA εB) ^ (m + n + 1) = ⊥`. -/
theorem productMap_ker_pow_eq_bot (εA : A →ₐ[R] R) (εB : B →ₐ[R] R) {m n : ℕ}
    (hA : RingHom.ker εA.toRingHom ^ (m + 1) = ⊥) (hB : RingHom.ker εB.toRingHom ^ (n + 1) = ⊥) :
    RingHom.ker (productMap εA εB).toRingHom ^ (m + n + 1) = ⊥ := by
  let I : Ideal (A ⊗[R] B) := (RingHom.ker εA.toRingHom).map (includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom
  let J : Ideal (A ⊗[R] B) := (RingHom.ker εB.toRingHom).map (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom
  have hI : I ^ (m + 1) = ⊥ := by
    dsimp only [I]
    rw [← Ideal.map_pow, hA, Ideal.map_bot]
  have hJ : J ^ (n + 1) = ⊥ := by
    dsimp only [J]
    rw [← Ideal.map_pow, hB, Ideal.map_bot]
  rw [productMap_ker]
  change (I ⊔ J) ^ (m + n + 1) = ⊥
  rw [← Ideal.add_eq_sup]
  exact (Commute.all I J).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hI hJ (by omega)

/-- If `ker ε` consists of nilpotent elements, there is at most one algebra map from `W` to a
reduced algebra `C`: it sends `w` to `algebraMap R C (ε w)`. -/
private theorem subsingleton_algHom_of_ker_le_nilradical {W C : Type*} [CommRing W]
    [Algebra R W] [CommRing C] [Algebra R C] [IsReduced C] (ε : W →ₐ[R] R)
    (hε : RingHom.ker ε.toRingHom ≤ nilradical W) : Subsingleton (W →ₐ[R] C) := by
  have key (f : W →ₐ[R] C) (w : W) : f w = algebraMap R C (ε w) := by
    have hw : w - algebraMap R W (ε w) ∈ RingHom.ker ε.toRingHom := by simp
    have hzero : f (w - algebraMap R W (ε w)) = 0 :=
      IsReduced.eq_zero _ ((mem_nilradical.mp (hε hw)).map f)
    rw [map_sub, AlgHom.commutes] at hzero
    exact sub_eq_zero.mp hzero
  exact ⟨fun f g ↦ AlgHom.ext fun w ↦ (key f w).trans (key g w).symm⟩

/-- Let `ε : W →ₐ[R] R` have kernel contained in the nilradical of `W`. Every algebra map
`f : A ⊗[R] W →ₐ[R] C` to a reduced algebra `C` satisfies
`f = (f.comp includeLeft).comp (augmentRight ε)`, that is,
`f (a ⊗ₜ w) = ε w • f (a ⊗ₜ 1)`. -/
theorem algHom_eq_comp_augmentRight_of_isReduced {W C : Type*} [CommRing W] [Algebra R W]
    [CommRing C] [Algebra R C] [IsReduced C] (ε : W →ₐ[R] R)
    (hε : RingHom.ker ε.toRingHom ≤ nilradical W) (f : A ⊗[R] W →ₐ[R] C) :
    f = (f.comp includeLeft).comp (augmentRight ε) := by
  apply ext
  · ext a
    simp
  · exact (subsingleton_algHom_of_ker_le_nilradical ε hε).elim _ _

end Algebra.TensorProduct

namespace AlgHom

/-- Let `ε : W →ₐ[K] K` be an augmentation of a commutative algebra over a field `K` whose kernel
is contained in the Jacobson radical `Ring.jacobson W`, for example in the nilradical of `W`
(`nilradical_le_jacobson`). Then `x : W` is a unit if and only if `ε x ≠ 0`. -/
theorem isUnit_iff_apply_ne_zero_of_ker_le_jacobson {K W : Type*} [Field K] [CommRing W]
    [Algebra K W] (ε : W →ₐ[K] K) (hε : RingHom.ker ε.toRingHom ≤ Ring.jacobson W) (x : W) :
    IsUnit x ↔ ε x ≠ 0 := by
  have : IsLocalHom (ε : W →+* K) :=
    (RingHom.isLocalHom_iff_ker_le_jacobson (g := (ε : W →+* K))
      (leftInverse_algebraMap ε).surjective).mpr hε
  rw [← isUnit_iff_ne_zero]
  exact (isUnit_map_iff (ε : W →+* K) x).symm

end AlgHom
