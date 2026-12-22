/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedInclusionMaps

/-!
# Algebra maps on ideal-power quotient products

A `k`-algebra map `f : R → S` with `Ideal.map f I ≤ J` induces linear maps
`I ^ n / I ^ (n + 1) → J ^ n / J ^ (n + 1)`. Their values are the classes of
`f x`. They preserve the quotient product and unit, commute with degree
transport, and satisfy composition laws for algebra maps and ideal containments.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uS uT

namespace Representation.StableIdealPowerProducts

open scoped TensorProduct

variable (k : Type uK) [CommRing k]
  {R : Type uR} [CommRing R] [Algebra k R]
  {S : Type uS} [CommRing S] [Algebra k S]
  (f : R →ₐ[k] S) (I : Ideal R) (J : Ideal S)
  (hIJ : Ideal.map f.toRingHom I ≤ J)

private theorem map_power_bound (n : ℕ) : Ideal.map f.toRingHom (I ^ n) ≤ J ^ n := by
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono hIJ n

/-- The algebra map restricted to the source and target ideal powers. -/
def powerMap (n : ℕ) : powerSubmodule k I n →ₗ[k] powerSubmodule k J n :=
  (f.toLinearMap.comp (powerSubmodule k I n).subtype).codRestrict
    (powerSubmodule k J n) (by
      intro x
      change f (x : R) ∈ J ^ n
      exact map_power_bound k f I J hIJ n (Ideal.mem_map_of_mem f.toRingHom x.property))

/-- The restricted algebra map has underlying value `f x`. -/
@[simp] theorem powerMap_val (n : ℕ) (x : powerSubmodule k I n) :
    (powerMap k f I J hIJ n x : S) = f (x : R) := rfl

/-- The algebra map descends to the quotients of successive ideal powers. -/
def gradedMap (n : ℕ) : gradedPiece k I n →ₗ[k] gradedPiece k J n :=
  (nextSubmodule k I n).mapQ (nextSubmodule k J n) (powerMap k f I J hIJ n) (by
    intro x hx
    change (powerMap k f I J hIJ n x : S) ∈ J ^ (n + 1)
    rw [powerMap_val]
    change (x : R) ∈ I ^ (n + 1) at hx
    exact map_power_bound k f I J hIJ (n + 1) (Ideal.mem_map_of_mem f.toRingHom hx))

/-- A representative `[x]` maps to the class with representative `f x`. -/
@[simp] theorem gradedMap_mk (n : ℕ) (x : powerSubmodule k I n) :
    gradedMap k f I J hIJ n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (powerMap k f I J hIJ n x) := rfl

/-- The maps on quotient coefficients commute with multiplication. -/
theorem gradedMap_product (a b : ℕ) :
    (gradedMap k f I J hIJ (a + b)).comp (gradedProduct k I a b) =
      (gradedProduct k J a b).comp
        (TensorProduct.map (gradedMap k f I J hIJ a) (gradedMap k f I J hIJ b)) := by
  apply TensorProduct.ext
  intro x y
  refine Submodule.Quotient.induction_on x ?_
  intro x
  refine Submodule.Quotient.induction_on y ?_
  intro y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, gradedMap_mk,
    gradedProduct_mk_tmul]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simpa only [powerMap_val] using (f.map_mul (x : R) (y : R))

/-- The maps on quotient coefficients preserve the degree-zero unit. -/
@[simp] theorem gradedMap_one :
    gradedMap k f I J hIJ 0 (oneClass k I) = oneClass k J := by
  rw [oneClass, gradedMap_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simpa only [powerMap_val, powerOne] using f.map_one

/-- The maps on quotient coefficients preserve the scalar coefficient map. -/
theorem gradedMap_unitMap :
    (gradedMap k f I J hIJ 0).comp (unitMap k I) = unitMap k J := by
  apply LinearMap.ext
  intro r
  simp only [LinearMap.comp_apply, unitMap_apply, map_smul, gradedMap_one]

/-- An algebra coefficient map commutes with equality transport in ideal degree. -/
theorem gradedMap_cast {a b : ℕ} (h : a = b) :
    (gradedCast k J h).comp (gradedMap k f I J hIJ a) =
      (gradedMap k f I J hIJ b).comp (gradedCast k I h) := by
  cases h
  simp only [gradedCast_rfl, LinearMap.id_comp, LinearMap.comp_id]

/-- The identity algebra map induces the identity map on every ideal-power quotient. -/
@[simp] theorem gradedMap_id (n : ℕ) :
    gradedMap k (AlgHom.id k R) I I
      (by
        change Ideal.map (RingHom.id R) I ≤ I
        simpa only [Ideal.map_id] using (le_refl I)) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

/-- Composition of algebra maps induces composition of quotient coefficient maps. -/
theorem gradedMap_comp {T : Type uT} [CommRing T] [Algebra k T]
    (g : S →ₐ[k] T) (K : Ideal T) (hJK : Ideal.map g.toRingHom J ≤ K) (n : ℕ) :
    (gradedMap k g J K hJK n).comp (gradedMap k f I J hIJ n) =
      gradedMap k (g.comp f) I K
        (Ideal.map_le_iff_le_comap.mpr (by
          intro x hx
          exact hJK (Ideal.mem_map_of_mem g.toRingHom
            (hIJ (Ideal.mem_map_of_mem f.toRingHom hx))))) n := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

/-- With the identity algebra map, the quotient coefficient map is the ideal-inclusion map. -/
theorem gradedMap_id_of_le {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    gradedMap k (AlgHom.id k R) I J
        (by change Ideal.map (RingHom.id R) I ≤ J; simpa only [Ideal.map_id] using h) n =
      gradedInclusion k I J h n := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

end Representation.StableIdealPowerProducts
