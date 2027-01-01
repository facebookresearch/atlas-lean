/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicReducedPowerBetaSquared
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.FiniteTransfers
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The transposition of two coordinates of a torus, deformed over an interval

Let `T` be a torus over a field, let `s` be the transposition of two of its coordinates `x` and `y`,
and let `Δ¹` be the algebraic interval. Suppose that finite correspondences form a category whose
composition is biadditive and in which taking graphs is functorial. Then there is a finite
correspondence from `Δ¹ × T` to `T` whose restriction to one end of the interval is the sum of the
identity and of `s`, and whose restriction to the other end is the sum of two endomorphisms of `T`
which factor through subtori where a coordinate is `1`.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory
open MotivicStandardSchemes FiniteTransferProductModels
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted

/-- The map of rings of Laurent polynomials over `k` given by a map `ρ` of the indices of their
coordinates: it sends the monomial with exponents `v` to the one with exponents `v ∘ ρ`. -/
public def coordinateRingMap {k : Type*} [Field k] {a b : ℕ} (ρ : Fin a → Fin b) :
    AddMonoidAlgebra k (Fin b → ℤ) →ₐ[k] AddMonoidAlgebra k (Fin a → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom k k
    { toFun := fun v => v ∘ ρ, map_zero' := rfl, map_add' := fun _ _ => rfl }

-- The map given by `ρ` sends the monomial with exponents `v` and coefficient `r` to the one with
-- exponents `v ∘ ρ` and coefficient `r`.
public theorem coordinateRingMap_single {k : Type*} [Field k] {a b : ℕ} (ρ : Fin a → Fin b)
    (v : Fin b → ℤ) (r : k) :
    coordinateRingMap ρ (AddMonoidAlgebra.single v r) = AddMonoidAlgebra.single (v ∘ ρ) r := by
  simp [coordinateRingMap]

/-- The map of tori given by a map `ρ` of the indices of their coordinates: on functions, it sends
the monomial with exponents `v` to the one with exponents `v ∘ ρ`. -/
@[expose] public def coordinateMap {k : Type} [Field k] {P : SmoothProductSystem k}
    (A : StandardSchemes P) {a b : ℕ} (ρ : Fin a → Fin b) : A.torus a ⟶ A.torus b :=
  torusMap A (coordinateRingMap ρ)

-- The tori over a field are integral schemes.
public instance torus_isIntegral {k : Type} [Field k] {P : SmoothProductSystem k}
    (A : StandardSchemes P) (n : ℕ) : _root_.AlgebraicGeometry.IsIntegral (A.torus n).scheme.left :=
  have : _root_.AlgebraicGeometry.IsIntegral
      (_root_.AlgebraicGeometry.Spec (.of (torusRing k n))) := inferInstance
  _root_.AlgebraicGeometry.IsIntegral.of_isIso (A.torusIso n).inv

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

/-! ## The quadratic cover of a Laurent polynomial ring by the symmetric functions of two
coordinates

Let `k` be a field and let `k[ℤⁿ⁺¹]` be the ring of Laurent polynomials in `n + 1` coordinates.
For two distinct coordinates `x_i` and `x_j` this section studies the map
`k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` which sends `X` to `x_i + x_j`, one of the coordinates of `k[ℤⁿ]` to the
product `x_i x_j`, and the other coordinates to the remaining coordinates. It is finite; every
ring map from its source to an algebraically closed field extends to its target; and two ring maps
from its target to a field with the same restriction to its source are equal or differ by the
transposition of `x_i` and `x_j`.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicTorusQuadraticCover

open MotivicCupSquare.Internal

variable (k : Type*) [Field k]

/- The ring of Laurent polynomials in `n` coordinates over `k`: the algebra of the group `ℤⁿ`. -/
private abbrev Laurent (n : ℕ) := AddMonoidAlgebra k (Fin n → ℤ)

variable {k}

/- The `l`-th coordinate of a ring of Laurent polynomials. -/
private def coordinate {n : ℕ} (l : Fin n) : Laurent k n := AddMonoidAlgebra.single (Pi.single l 1)
    1

section Points

variable {κ : Type*} [Field κ] {n : ℕ}

private theorem coordinate_ne_zero (f : Laurent k n →+* κ) (l : Fin n) : f (coordinate l) ≠ 0 := by
  have h : (coordinate l : Laurent k n) * AddMonoidAlgebra.single (-Pi.single l 1) 1 = 1 := by
    rw [coordinate, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      AddMonoidAlgebra.one_def]
  intro h₀
  have h' := congrArg f h
  rw [map_mul, h₀, zero_mul, map_one] at h'
  exact zero_ne_one h'

/- The value on a monomial of a ring map to a field is the product of the powers of its values on
the coordinates. -/
private theorem map_monomial (f : Laurent k n →+* κ) (v : Fin n → ℤ) :
    f (AddMonoidAlgebra.single v 1) = ∏ l, f (coordinate l) ^ v l := by
  let φ : Multiplicative (Fin n → ℤ) →* κˣ :=
    MonoidHom.toHomUnits ((f : Laurent k n →* κ).comp (AddMonoidAlgebra.of k (Fin n → ℤ)))
  have hφ (w : Fin n → ℤ) : ((φ (Multiplicative.ofAdd w) : κˣ) : κ) =
      f (AddMonoidAlgebra.single w 1) := rfl
  have hv : Multiplicative.ofAdd v =
      ∏ l, Multiplicative.ofAdd (Pi.single l 1 : Fin n → ℤ) ^ v l := by
    simp_rw [← ofAdd_zsmul]
    rw [← ofAdd_sum]
    congr 1
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hφ, hv, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, hφ, coordinate]

/- Two ring maps to a field are equal when they agree on the constants and on the coordinates. -/
private theorem point_ext {f g : Laurent k n →+* κ}
    (h₀ : ∀ a : k, f (AddMonoidAlgebra.single 0 a) = g (AddMonoidAlgebra.single 0 a))
    (h : ∀ l, f (coordinate l) = g (coordinate l)) : f = g := by
  refine AddMonoidAlgebra.ringHom_ext h₀ fun v => ?_
  rw [map_monomial, map_monomial]
  exact Finset.prod_congr rfl fun l _ => by rw [h l]

end Points

/- The endomorphism of a ring of Laurent polynomials given by a permutation `π` of the coordinates
sends the coordinate `x_l` to `x_(π⁻¹ l)`. -/
private theorem coordinateRingMap_coordinate {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n) :
    coordinateRingMap (k := k) π (coordinate l) = coordinate (π.symm l) := by
  rw [coordinate, coordinateRingMap_single, coordinate]
  congr 1
  ext m
  simp [Pi.single_apply, Equiv.eq_symm_apply]

variable {n : ℕ} (j : Fin (n + 1)) (i : Fin n)

/- The map of exponents `ℤⁿ → ℤⁿ⁺¹` which gives the `i`-th exponent both to the coordinate `x_j`
and to `x_(j.succAbove i)`, and the other exponents to the remaining coordinates. -/
private def coverExponent : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun v := Fin.insertNth j (v i) v
  map_zero' := by ext l; cases l using Fin.succAboveCases j <;> simp
  map_add' v w := by ext l; cases l using Fin.succAboveCases j <;> simp

/- The map of Laurent polynomial rings which sends the `i`-th coordinate to the product of
`x_(j.succAbove i)` and `x_j`, and the other coordinates to the remaining ones. -/
private def coverBase : Laurent k n →ₐ[k] Laurent k (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom k k (coverExponent j i)

/- The base `k[ℤⁿ] ⟶ k[ℤⁿ⁺¹]` of the quadratic cover sends the monomial with exponents `v` and
coefficient `a` to the monomial with coefficient `a` whose exponents at `x_j` and at
`x_(j.succAbove i)` are `v i` and whose other exponents are the remaining ones of `v`. -/
private theorem coverBase_single (v : Fin n → ℤ) (a : k) :
    coverBase j i (AddMonoidAlgebra.single v a) =
      AddMonoidAlgebra.single (coverExponent j i v) a := by
  simp [coverBase]

private theorem coverBase_coordinate_self :
    coverBase (k := k) j i (coordinate i) = coordinate (j.succAbove i) * coordinate j := by
  rw [coordinate, coverBase_single, coordinate, coordinate, AddMonoidAlgebra.single_mul_single,
    mul_one]
  congr 1
  ext l
  cases l using Fin.succAboveCases j <;> simp [coverExponent, Pi.single_apply, Fin.succAbove_ne]

private theorem coverBase_coordinate_of_ne {l : Fin n} (h : l ≠ i) :
    coverBase (k := k) j i (coordinate l) = coordinate (j.succAbove l) := by
  rw [coordinate, coverBase_single, coordinate]
  congr 1
  ext m
  cases m using Fin.succAboveCases j <;>
    simp [coverExponent, Pi.single_apply, h.symm, (Fin.succAbove_ne j l).symm]

/- The quadratic cover `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` given by two distinct coordinates `x_j` and
`x_(j.succAbove i)`: it sends `X` to their sum, the `i`-th coordinate to their product and the other
coordinates to the remaining ones. -/
private def coverMap : Polynomial (Laurent k n) →ₐ[k] Laurent k (n + 1) :=
  Polynomial.eval₂AlgHom (coverBase j i) (coordinate (j.succAbove i) + coordinate j)
    (fun _ => Commute.all _ _)

/- The quadratic cover `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` restricts to its base `k[ℤⁿ] ⟶ k[ℤⁿ⁺¹]` on the constant
polynomials. -/
private theorem coverMap_C (a : Laurent k n) : coverMap j i (Polynomial.C a) = coverBase j i a := by
  simp [coverMap]

/- The quadratic cover `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` given by the two coordinates `x_(j.succAbove i)` and
`x_j` sends `X` to their sum. -/
private theorem coverMap_X : coverMap (k := k) j i Polynomial.X =
    coordinate (j.succAbove i) + coordinate j := by
  simp [coverMap]

section Points

variable {κ : Type*} [Field κ]

/- Consider the map `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` which sends `X` to the sum of two distinct coordinates `x`
and `y`, one of the coordinates of `k[ℤⁿ]` to the product `x y`, and the other ones to the remaining
coordinates. Two ring maps from `k[ℤⁿ⁺¹]` to a field with the same restriction to `k[ℤⁿ][X]` are
equal or differ by the transposition of `x` and `y`. -/
private theorem eq_or_eq_comp_of_comp_coverMap_eq (a c : Laurent k (n + 1) →+* κ)
    (h : a.comp (coverMap j i).toRingHom = c.comp (coverMap j i).toRingHom) :
    c = a ∨ c = a.comp (coordinateRingMap (Equiv.swap (j.succAbove i) j)).toRingHom := by
  have h₀ (r : Laurent k n) : a (coverBase j i r) = c (coverBase j i r) := by
    have := RingHom.congr_fun h (Polynomial.C r)
    simpa [coverMap_C] using this
  have hX : a (coordinate (j.succAbove i)) + a (coordinate j) =
      c (coordinate (j.succAbove i)) + c (coordinate j) := by
    have := RingHom.congr_fun h Polynomial.X
    simpa [coverMap_X] using this
  have hp : a (coordinate (j.succAbove i)) * a (coordinate j) =
      c (coordinate (j.succAbove i)) * c (coordinate j) := by
    have := h₀ (coordinate i)
    simpa [coverBase_coordinate_self] using this
  have hl (l : Fin n) (hl : l ≠ i) :
      a (coordinate (j.succAbove l)) = c (coordinate (j.succAbove l)) := by
    have := h₀ (coordinate l)
    rwa [coverBase_coordinate_of_ne j i hl] at this
  have hk (r : k) : a (AddMonoidAlgebra.single 0 r) = c (AddMonoidAlgebra.single 0 r) := by
    have := h₀ (AddMonoidAlgebra.single 0 r)
    rwa [coverBase_single, map_zero] at this
  have hroot : (c (coordinate j) - a (coordinate j)) *
      (c (coordinate j) - a (coordinate (j.succAbove i))) = 0 := by
    linear_combination hp - c (coordinate j) * hX
  rcases mul_eq_zero.1 hroot with h₁ | h₁
  · left
    have hj : c (coordinate j) = a (coordinate j) := sub_eq_zero.1 h₁
    refine point_ext (fun r => (hk r).symm) fun l => ?_
    cases l using Fin.succAboveCases j with
    | x => exact hj
    | p l =>
      by_cases hli : l = i
      · subst hli
        linear_combination -hX - hj
      · exact (hl l hli).symm
  · right
    have hj : c (coordinate j) = a (coordinate (j.succAbove i)) := sub_eq_zero.1 h₁
    refine point_ext (fun r => ?_) fun l => ?_
    · rw [← hk r]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coordinateRingMap_single]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coordinateRingMap_coordinate, Equiv.symm_swap]
      cases l using Fin.succAboveCases j with
      | x => rw [Equiv.swap_apply_right]; exact hj
      | p l =>
        by_cases hli : l = i
        · subst hli
          rw [Equiv.swap_apply_left]
          linear_combination -hX - hj
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h' => hli (Fin.succAbove_right_injective h'))
            (Fin.succAbove_ne j l)]
          exact (hl l hli).symm

/- Consider the map `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` which sends `X` to the sum of two distinct coordinates `x`
and `y`, one of the coordinates of `k[ℤⁿ]` to the product `x y`, and the other ones to the remaining
coordinates. Every ring map from `k[ℤⁿ][X]` to an algebraically closed field is the restriction of a
ring map from `k[ℤⁿ⁺¹]`. -/
private theorem exists_comp_coverMap_eq [IsAlgClosed κ] (b : Polynomial (Laurent k n) →+* κ) :
    ∃ a : Laurent k (n + 1) →+* κ, a.comp (coverMap j i).toRingHom = b := by
  classical
  let b₀ : Laurent k n →+* κ := b.comp Polynomial.C
  let s := b Polynomial.X
  let p := b₀ (coordinate i)
  have hp : p ≠ 0 := coordinate_ne_zero b₀ i
  obtain ⟨α, hα⟩ : ∃ α : κ, α * α - s * α + p = 0 := by
    have hd : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p :
        Polynomial κ).degree = 2 := by compute_degree!
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ (by rw [hd]; decide)
    refine ⟨α, ?_⟩
    simpa [pow_two] using hα
  have hα₀ : α ≠ 0 := by
    rintro rfl
    simp [hp] at hα
  have hα₁ : (s - α) * α = p := by linear_combination -hα
  have hα₂ : s - α ≠ 0 := by
    intro h₀
    rw [h₀, zero_mul] at hα₁
    exact hp hα₁.symm
  let w : Fin (n + 1) → κˣ := Fin.insertNth j (Units.mk0 α hα₀) fun l =>
    if l = i then Units.mk0 (s - α) hα₂ else Units.mk0 (b₀ (coordinate l)) (coordinate_ne_zero b₀ l)
  let g : Multiplicative (Fin (n + 1) → ℤ) →* κˣ :=
    { toFun := fun v => ∏ l, w l ^ (Multiplicative.toAdd v l)
      map_one' := by simp
      map_mul' := fun v v' => by simp [zpow_add, Finset.prod_mul_distrib] }
  let a : Laurent k (n + 1) →+* κ := AddMonoidAlgebra.liftNCRingHom
    (b₀.comp AddMonoidAlgebra.singleZeroRingHom) ((Units.coeHom κ).comp g)
    fun _ _ => Commute.all _ _
  have ha (v : Fin (n + 1) → ℤ) (r : k) : a (AddMonoidAlgebra.single v r) =
      b₀ (AddMonoidAlgebra.single 0 r) * ((g (Multiplicative.ofAdd v) : κˣ) : κ) := by
    simp [a]
  have hw (l : Fin (n + 1)) : a (coordinate l) = w l := by
    have h₁ : g (Multiplicative.ofAdd (Pi.single l 1)) = w l := by
      change ∏ m, w m ^ ((Pi.single l 1 : Fin (n + 1) → ℤ) m) = w l
      rw [Finset.prod_eq_single l]
      · simp
      · intro m _ hm
        simp [hm]
      · simp
    rw [coordinate, ha, h₁, ← AddMonoidAlgebra.one_def, map_one, one_mul]
  have hwj : (w j : κ) = α := by simp [w]
  have hwi : (w (j.succAbove i) : κ) = s - α := by simp [w]
  have hwl (l : Fin n) (hl : l ≠ i) : (w (j.succAbove l) : κ) = b₀ (coordinate l) := by
    simp [w, hl]
  refine ⟨a, Polynomial.ringHom_ext' ?_ ?_⟩
  · refine point_ext (fun r => ?_) fun l => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coverMap_C,
        coverBase_single, map_zero, ha]
      simp [b₀]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coverMap_C]
      by_cases hl : l = i
      · subst hl
        rw [coverBase_coordinate_self, map_mul, hw, hw, hwi, hwj, hα₁]
        rfl
      · rw [coverBase_coordinate_of_ne j i hl, hw, hwl l hl]
        rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coverMap_X, map_add,
      hw, hwi, hwj]
    simp [s]

end Points

/- The target of the quadratic cover is generated by `x_j` over the source. -/
private theorem adjoin_coordinate_eq_top :
    letI := (coverMap (k := k) j i).toRingHom.toAlgebra
    Algebra.adjoin (Polynomial (Laurent k n)) {(coordinate j : Laurent k (n + 1))} = ⊤ := by
  let := (coverMap (k := k) j i).toRingHom.toAlgebra
  set S := Algebra.adjoin (Polynomial (Laurent k n)) {(coordinate j : Laurent k (n + 1))}
  have hS (r : Polynomial (Laurent k n)) : coverMap j i r ∈ S := S.algebraMap_mem r
  have hj : (coordinate j : Laurent k (n + 1)) ∈ S := Algebra.subset_adjoin rfl
  have hi : (coordinate (j.succAbove i) : Laurent k (n + 1)) ∈ S := by
    have h := S.sub_mem (hS Polynomial.X) hj
    rwa [coverMap_X, add_sub_cancel_right] at h
  have hj' : (AddMonoidAlgebra.single (-Pi.single j 1) 1 : Laurent k (n + 1)) ∈ S := by
    have h := S.mul_mem hi (hS (Polynomial.C (AddMonoidAlgebra.single (-Pi.single i 1) 1)))
    rw [coverMap_C, coverBase_single, coordinate, AddMonoidAlgebra.single_mul_single, mul_one] at h
    convert h using 2
    ext l
    cases l using Fin.succAboveCases j <;>
      simp [coverExponent, Pi.single_apply, (Fin.succAbove_ne j _).symm]
  have hpow (m : ℤ) : (AddMonoidAlgebra.single (m • Pi.single j 1) 1 : Laurent k (n + 1)) ∈ S := by
    induction m using Int.induction_on with
    | zero =>
      rw [zero_smul, ← AddMonoidAlgebra.one_def]
      exact S.one_mem
    | succ m hm =>
      have h := S.mul_mem hm hj
      rwa [coordinate, AddMonoidAlgebra.single_mul_single, mul_one, ← add_one_zsmul] at h
    | pred m hm =>
      have h := S.mul_mem hm hj'
      rwa [AddMonoidAlgebra.single_mul_single, mul_one, ← sub_one_zsmul] at h
  rw [eq_top_iff]
  rintro f -
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add f g hf hg => exact S.add_mem hf hg
  | single v a =>
    have h := S.mul_mem (hS (Polynomial.C (AddMonoidAlgebra.single (fun l => v (j.succAbove l)) a)))
      (hpow (v j - v (j.succAbove i)))
    rw [coverMap_C, coverBase_single, AddMonoidAlgebra.single_mul_single, mul_one] at h
    convert h using 2
    ext l
    cases l using Fin.succAboveCases j <;>
      simp [coverExponent, Fin.succAbove_ne]

/- The coordinate `x_j` is a root of a monic quadratic polynomial over the source of the quadratic
cover. -/
private theorem coordinate_sq : (coordinate j : Laurent k (n + 1)) * coordinate j -
    coverMap j i Polynomial.X * coordinate j + coverMap j i (Polynomial.C (coordinate i)) = 0 := by
  rw [coverMap_X, coverMap_C, coverBase_coordinate_self]
  ring

/- The map `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` which sends `X` to the sum of two distinct coordinates `x` and `y`,
one of the coordinates of `k[ℤⁿ]` to the product `x y`, and the other ones to the remaining
coordinates, is finite. -/
private theorem coverMap_finite : (coverMap (k := k) j i).toRingHom.Finite := by
  let := (coverMap (k := k) j i).toRingHom.toAlgebra
  have hint : IsIntegral (Polynomial (Laurent k n)) (coordinate j : Laurent k (n + 1)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C Polynomial.X * Polynomial.X +
      Polynomial.C (Polynomial.C (coordinate i)), by monicity!, ?_⟩
    have h := coordinate_sq (k := k) j i
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, pow_two]
    exact h
  have h := hint.fg_adjoin_singleton
  rw [adjoin_coordinate_eq_top] at h
  exact ⟨h⟩

/- Consider the map `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]` which sends `X` to the sum of two distinct coordinates `x`
and `y`, one of the coordinates of `k[ℤⁿ]` to the product `x y`, and the other ones to the remaining
coordinates. Let `L` be an extension of a field `K`, and let `k[ℤⁿ][X] ⟶ K` and `k[ℤⁿ⁺¹] ⟶ L` be
ring maps compatible with this map and with the inclusion of `K` in `L`. If every element of `L` is
a quotient of two values of the second one, then the degree `Module.finrank K L` is at most `2`. -/
private theorem finrank_le_two {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : Polynomial (Laurent k n) →+* K) (g : Laurent k (n + 1) →+* L)
    (h : (algebraMap K L).comp f = g.comp (coverMap j i).toRingHom)
    (hg : ∀ l : L, ∃ r s : Laurent k (n + 1), l = g r / g s) :
    Module.finrank K L ≤ 2 := by
  let := (coverMap (k := k) j i).toRingHom.toAlgebra
  let x : L := g (coordinate j)
  have hf (r : Polynomial (Laurent k n)) : g (coverMap j i r) = algebraMap K L (f r) :=
    (RingHom.congr_fun h r).symm
  let P : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (f Polynomial.X) * Polynomial.X +
    Polynomial.C (f (Polynomial.C (coordinate i)))
  have hP : P.Monic := by unfold P; monicity!
  have hPd : P.natDegree = 2 := by unfold P; compute_degree!
  have hx : Polynomial.aeval x P = 0 := by
    have h₁ := congrArg g (coordinate_sq (k := k) j i)
    rw [map_add, map_sub, map_mul, map_mul, map_zero, hf, hf] at h₁
    simpa [P, x, pow_two] using h₁
  have hint : IsIntegral K x := ⟨P, hP, by rwa [← Polynomial.aeval_def]⟩
  have hmem (r : Laurent k (n + 1)) : g r ∈ IntermediateField.adjoin K {x} := by
    have hr : r ∈ Algebra.adjoin (Polynomial (Laurent k n))
        {(coordinate j : Laurent k (n + 1))} := by
      rw [adjoin_coordinate_eq_top]
      trivial
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact IntermediateField.mem_adjoin_simple_self K x
    | algebraMap r =>
      change g (coverMap j i r) ∈ _
      rw [hf]
      exact IntermediateField.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have htop : IntermediateField.adjoin K {x} = ⊤ := by
    rw [eq_top_iff]
    rintro l -
    obtain ⟨r, s, rfl⟩ := hg l
    exact div_mem (hmem r) (hmem s)
  calc
    Module.finrank K L = Module.finrank K (⊤ : IntermediateField K L) :=
      IntermediateField.finrank_top'.symm
    _ = Module.finrank K (IntermediateField.adjoin K {x}) := by rw [htop]
    _ = (minpoly K x).natDegree := IntermediateField.adjoin.finrank hint
    _ ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hx) hP.ne_zero
    _ = 2 := hPd

end MathlibExt.AlgebraicGeometry.MotivicTorusQuadraticCover

end

/-! ## The quotient of a torus by the transposition of two coordinates

The quotient map of a torus over a field by the transposition of two of its coordinates `x` and `y`
is here the morphism given by the functions `x + y`, `x * y` and the other coordinates. This
morphism is finite and surjective, it does not change under the transposition, and two points with
values in the same field and with the same image are equal or exchanged by the transposition.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTorusTransposition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicTorusQuadraticCover MotivicCupSquare.Internal
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted

variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)

include A in
private theorem torusRing_isNoetherianRing (n : ℕ) : IsNoetherianRing (torusRing k n) := by
  have : IsLocallyNoetherian (Spec (.of (torusRing k n))) :=
    isLocallyNoetherian_of_isOpenImmersion (A.torusIso n).inv
  exact isLocallyNoetherian_Spec.1 this

include A in
private theorem torusRing_smooth (n : ℕ) : Algebra.Smooth k (torusRing k n) := by
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (torusRing k n)))) := by
    have h₁ : Spec.map (CommRingCat.ofHom (algebraMap k (torusRing k n))) =
        (A.torusIso n).inv ≫ (A.torus n).scheme.hom := by
      rw [A.torus_base, Iso.inv_hom_id_assoc]
    rw [h₁]
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at h
  exact RingHom.smooth_algebraMap.1 h

/- The spectrum of the polynomial ring in one variable over the ring of Laurent polynomials in `n`
coordinates over a field, as a smooth scheme. For `n ≥ 1` it serves as the quotient of the torus
with `n + 1` coordinates by the transposition of two coordinates `x` and `y`: the variable stands
for `x + y`, one of the `n` coordinates for `x * y`, and the other ones for the remaining
coordinates. -/
private def quotientScheme (n : ℕ) : SmoothScheme k :=
  letI X : Over (Spec (.of k)) := Over.mk
    (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial (torusRing k n)))))
  haveI : Smooth X.hom := by
    have := torusRing_smooth A n
    have : Algebra.Smooth (torusRing k n) (Polynomial (torusRing k n)) :=
      ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth k (Polynomial (torusRing k n)) :=
      Algebra.Smooth.comp k (torusRing k n) (Polynomial (torusRing k n))
    change Smooth (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2 this
  haveI : IsSeparated X.hom := inferInstanceAs (IsSeparated (Spec.map _))
  haveI : QuasiCompact X.hom := inferInstanceAs (QuasiCompact (Spec.map _))
  haveI : IsNoetherian X.left := by
    have := torusRing_isNoetherianRing A n
    have : IsNoetherianRing (Polynomial (torusRing k n)) := inferInstance
    change IsNoetherian (Spec (.of (Polynomial (torusRing k n))))
    exact {}
  { scheme := X }

/- The spectrum of the polynomial ring in one variable over the ring of Laurent polynomials in `n`
coordinates over a field is an integral scheme. -/
private instance quotientScheme_isIntegral (n : ℕ) : IsIntegral (quotientScheme A n).scheme.left :=
  inferInstanceAs (IsIntegral (Spec (.of (Polynomial (torusRing k n)))))

variable {n : ℕ} (j : Fin (n + 1)) (i : Fin n)

/- The quotient map of the `(n + 1)`-dimensional torus by the transposition of its coordinates
`x = x_(j.succAbove i)` and `y = x_j`: the morphism given by the functions `x + y`, `x * y` and the
other coordinates. -/
private def quotientMap : A.torus (n + 1) ⟶ quotientScheme A n :=
  Over.homMk ((A.torusIso (n + 1)).hom ≫ Spec.map (CommRingCat.ofHom (coverMap j i).toRingHom)) (by
    rw [A.torus_base, Category.assoc]
    change _ ≫ Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap])

/- Under the identification of a torus with the spectrum of a ring of Laurent polynomials, the
quotient map of the torus by the transposition of two coordinates is given on functions by the
quadratic cover `k[ℤⁿ][X] ⟶ k[ℤⁿ⁺¹]`. -/
private theorem quotientMap_left : (quotientMap A j i).left =
    (A.torusIso (n + 1)).hom ≫ Spec.map (CommRingCat.ofHom (coverMap j i).toRingHom) := rfl

/- The quotient map of a torus over a field by the transposition of two coordinates is finite. -/
private instance quotientMap_isFinite : IsFinite (quotientMap A j i).left := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (coverMap (k := k) j i).toRingHom)) :=
    (IsFinite.SpecMap_iff _).2 (coverMap_finite j i)
  rw [quotientMap_left]
  infer_instance

private theorem range_quotientMap : Set.range (quotientMap A j i).left = Set.univ := by
  have hiso : Set.range (A.torusIso (n + 1)).hom = Set.univ :=
    (A.torusIso (n + 1)).hom.homeomorph.surjective.range_eq
  rw [quotientMap_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  erw [hiso]
  rw [Set.image_univ, Set.eq_univ_iff_forall]
  intro b
  let κ := AlgebraicClosure b.asIdeal.ResidueField
  let ψ : Polynomial (torusRing k n) →+* κ := (algebraMap b.asIdeal.ResidueField κ).comp
    (algebraMap (Polynomial (torusRing k n)) b.asIdeal.ResidueField)
  obtain ⟨a, ha⟩ := exists_comp_coverMap_eq j i ψ
  have hker : RingHom.ker ψ = b.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (algebraMap b.asIdeal.ResidueField κ).injective,
      Ideal.ker_algebraMap_residueField]
  refine ⟨⟨RingHom.ker a, RingHom.ker_isPrime a⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (coverMap j i).toRingHom (RingHom.ker a) = b.asIdeal
  rw [RingHom.comap_ker, ha, hker]

/- Elements of the residue field of a point of an affine scheme are quotients of values of
functions. -/
private theorem exists_div_eq_of_residueField (R : CommRingCat.{0}) (x : Spec R)
    (l : (Spec R).residueField x) :
    ∃ r s : R, l = ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial ≫
        (Spec R).residue x) r / ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial ≫
        (Spec R).residue x) s := by
  let e := (Scheme.Spec.residueFieldIso R x).commRingCatIsoToRingEquiv
  obtain ⟨r, s, h⟩ : ∃ r s : R, e l =
      algebraMap R x.asIdeal.ResidueField r / algebraMap R x.asIdeal.ResidueField s := by
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := R ⧸ x.asIdeal) (e l)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨r, s, hab.symm⟩
  refine ⟨r, s, ?_⟩
  have hr (t : R) : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial ≫
      (Spec R).residue x) t = e.symm (algebraMap R x.asIdeal.ResidueField t) := by
    rw [← Scheme.Spec.algebraMap_residueFieldIso_inv]
    rfl
  rw [hr, hr, ← map_div₀, ← h, RingEquiv.symm_apply_apply]

private theorem residueDegree_SpecMap_coverMap_le (x : Spec (.of (torusRing k (n + 1)))) :
    (Spec.map (CommRingCat.ofHom (coverMap (k := k) j i).toRingHom)).residueDegree x ≤ 2 := by
  set φ := CommRingCat.ofHom (coverMap (k := k) j i).toRingHom
  let := ((Spec.map φ).residueFieldMap x).hom.toAlgebra
  rw [Scheme.Hom.residueDegree]
  refine finrank_le_two j i
    ((Scheme.ΓSpecIso _).inv ≫ (Spec _).presheaf.germ ⊤ (Spec.map φ x) trivial ≫
        (Spec _).residue (Spec.map φ x)).hom
    ((Scheme.ΓSpecIso _).inv ≫ (Spec _).presheaf.germ ⊤ x trivial ≫ (Spec _).residue x).hom ?_
    (exists_div_eq_of_residueField _ x)
  have h₁ := Scheme.Γevaluation_naturality (Spec.map φ) x
  have h₂ : ((Scheme.ΓSpecIso _).inv ≫ (Spec _).Γevaluation (Spec.map φ x)) ≫
      (Spec.map φ).residueFieldMap x = φ ≫ (Scheme.ΓSpecIso _).inv ≫ (Spec _).Γevaluation x := by
    rw [Category.assoc, h₁, Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg CommRingCat.Hom.hom h₂

private theorem residueDegree_quotientMap_le (t : (A.torus (n + 1)).scheme.left) :
    (quotientMap A j i).left.residueDegree t ≤ 2 := by
  rw [quotientMap_left, Scheme.Hom.residueDegree_comp,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (A.torusIso (n + 1)).hom, mul_one]
  exact residueDegree_SpecMap_coverMap_le j i _

/-! ### The transposition of two coordinates -/

/- Under the identifications of two tori with spectra of rings of Laurent polynomials, the morphism
of tori given by a map of these rings is the morphism of spectra which it gives. -/
private theorem torusMap_left {m n : ℕ} (f : torusRing k n →ₐ[k] torusRing k m) :
    (torusMap A f).left = (A.torusIso m).hom ≫ Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      (A.torusIso n).inv := rfl

private theorem coordinateMap_eq {a b : ℕ} (ρ : Fin a → Fin b) :
    coordinateMap A ρ = torusMap A (coordinateRingMap ρ) := rfl

/- Two points of the torus with values in the same field and with the same image in the quotient are
equal or differ by the transposition. -/
private theorem eq_or_eq_of_comp_quotientMap_eq {κ : Type} [Field κ]
    (a c : Spec (.of κ) ⟶ (A.torus (n + 1)).scheme.left)
    (h : a ≫ (quotientMap A j i).left = c ≫ (quotientMap A j i).left) :
    c = a ∨ c = a ≫ (coordinateMap A (Equiv.swap (j.succAbove i) j)).left := by
  obtain ⟨α, hα⟩ := Spec.map_surjective (a ≫ (A.torusIso (n + 1)).hom)
  obtain ⟨γ, hγ⟩ := Spec.map_surjective (c ≫ (A.torusIso (n + 1)).hom)
  have ha : a = Spec.map α ≫ (A.torusIso (n + 1)).inv := by rw [hα]; simp
  have hc : c = Spec.map γ ≫ (A.torusIso (n + 1)).inv := by rw [hγ]; simp
  have h₁ : CommRingCat.ofHom (coverMap (k := k) j i).toRingHom ≫ α =
      CommRingCat.ofHom (coverMap (k := k) j i).toRingHom ≫ γ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hα, hγ, Category.assoc, Category.assoc]
    exact h
  rcases eq_or_eq_comp_of_comp_coverMap_eq j i α.hom γ.hom (congrArg CommRingCat.Hom.hom h₁) with
    h₂ | h₂
  · left
    have : γ = α := CommRingCat.hom_ext h₂
    rw [ha, hc, this]
  · right
    have : γ = CommRingCat.ofHom (coordinateRingMap (Equiv.swap (j.succAbove i) j)).toRingHom ≫ α :=
      CommRingCat.hom_ext h₂
    rw [ha, hc, this, coordinateMap_eq, torusMap_left, Spec.map_comp]
    simp

/- The transposition moves some point of the torus. -/
private theorem exists_swap_ne :
    ∃ t, (coordinateMap A (Equiv.swap (j.succAbove i) j)).left t ≠ t := by
  let f : torusRing k (n + 1) →+* torusRing k n := (A.torusMaps.insert n (j.succAbove i)).toRingHom
  have hf (l : Fin (n + 1)) : f (coordinate l) =
      AddMonoidAlgebra.single (fun m => (Pi.single l 1 : Fin (n + 1) → ℤ)
        ((j.succAbove i).succAbove m)) 1 := A.torusMaps.monomial_eq _ _ _ _
  have hi : f (coordinate (j.succAbove i)) = 1 := by
    rw [hf, AddMonoidAlgebra.one_def]
    congr 1
    ext m
    simp [Fin.succAbove_ne]
  have hj : f (coordinate j) ≠ 1 := by
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne j i).symm
    rw [hf, AddMonoidAlgebra.one_def]
    intro h
    have h₁ := congrFun ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h) m
    simp [hm] at h₁
  let p : Spec (.of (torusRing k (n + 1))) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  refine ⟨(A.torusIso (n + 1)).inv p, fun h => ?_⟩
  have h₁ : (coordinateMap A (Equiv.swap (j.succAbove i) j)).left ((A.torusIso (n + 1)).inv p) =
      (A.torusIso (n + 1)).inv (Spec.map (CommRingCat.ofHom
        (coordinateRingMap (k := k) (Equiv.swap (j.succAbove i) j)).toRingHom) p) := by
    have h₂ : (A.torusIso (n + 1)).inv ≫ (coordinateMap A (Equiv.swap (j.succAbove i) j)).left =
        Spec.map (CommRingCat.ofHom
          (coordinateRingMap (k := k) (Equiv.swap (j.succAbove i) j)).toRingHom) ≫
          (A.torusIso (n + 1)).inv := by
      rw [coordinateMap_eq, torusMap_left, Iso.inv_hom_id_assoc]
    exact congrArg (fun g : Spec (.of (torusRing k (n + 1))) ⟶ (A.torus (n + 1)).scheme.left =>
      g p) h₂
  rw [h₁] at h
  have h₃ := (A.torusIso (n + 1)).inv.homeomorph.injective h
  have h₄ : Ideal.comap (coordinateRingMap (k := k) (Equiv.swap (j.succAbove i) j)).toRingHom
      (RingHom.ker f) = RingHom.ker f := congrArg PrimeSpectrum.asIdeal h₃
  have h₅ : (coordinate j - 1 : torusRing k (n + 1)) ∈ RingHom.ker f := by
    rw [← h₄, Ideal.mem_comap, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, coordinateRingMap_coordinate,
      Equiv.symm_swap, Equiv.swap_apply_right, map_one, hi, sub_self]
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h₅
  exact hj h₅

/- The transposition of two coordinates is an involution. -/
private theorem swap_comp_self {m : ℕ} (a b : Fin m) :
    coordinateMap A (Equiv.swap a b) ≫ coordinateMap A (Equiv.swap a b) = 𝟙 _ := by
  rw [coordinateMap_eq, torusMap_comp]
  have h : (coordinateRingMap (k := k) (Equiv.swap a b)).comp (coordinateRingMap (Equiv.swap a b)) =
      AlgHom.id k _ := by
    apply AddMonoidAlgebra.algHom_ext
    · intro v
      simp only [AlgHom.comp_apply, coordinateRingMap_single, AlgHom.id_apply]
      congr 1
      ext l
      simp
    · ext
  rw [h]
  apply Over.OverMorphism.ext
  rw [torusMap_left]
  change _ ≫ Spec.map (𝟙 _) ≫ _ = 𝟙 _
  simp

/- The transposition does not change the quotient map. -/
private theorem swap_comp_quotientMap :
    coordinateMap A (Equiv.swap (j.succAbove i) j) ≫ quotientMap A j i = quotientMap A j i := by
  apply Over.OverMorphism.ext
  change (coordinateMap A _).left ≫ (quotientMap A j i).left = _
  rw [coordinateMap_eq, torusMap_left, quotientMap_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply Polynomial.ringHom_ext'
  · refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun v => ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, coverMap_C,
        coverBase_single, coordinateRingMap_single, map_zero]
      rfl
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, coverMap_C,
        coverBase_single, coordinateRingMap_single]
      congr 1
      ext l
      cases l using Fin.succAboveCases j with
      | x => simp [coverExponent]
      | p l =>
        by_cases hl : l = i
        · subst hl
          simp [coverExponent]
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
            (fun h' => hl (Fin.succAbove_right_injective h')) (Fin.succAbove_ne j l)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, coverMap_X, map_add,
      coordinateRingMap_coordinate, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact add_comm _ _

end MathlibExt.AlgebraicGeometry.MotivicTorusTransposition

end

/-! ## A deformation of the quotient map of a torus by a transposition

Let `B` be the target of the quotient map of a torus by the transposition of two coordinates `x` and
`y`, with the coordinates `s = x + y`, `x * y` and the remaining ones. This section constructs the
map from the product of the algebraic interval and the torus to `B` for which the coordinate `s` is
`t₀ * (x + y) + t₁ * (1 + x * y)`, where `t₀` and `t₁` are the barycentric coordinates of the
interval. At one end of the interval it is the quotient map; at the other end it is the quotient map
preceded by the endomorphism of the torus with `x ↦ 1` and `y ↦ x * y`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicTorusDeformation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicTorusQuadraticCover MotivicTorusTransposition MotivicCupSquare.Internal
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted
open scoped Simplicial

/-! ### Morphisms to affine schemes -/

/- The morphism `S ⟶ Spec R` given by a ring map from `R` to the global functions on `S`. -/
private def toAffine {S : Scheme.{0}} {R : CommRingCat.{0}} (φ : R ⟶ Γ(S, ⊤)) : S ⟶ Spec R :=
  S.toSpecΓ ≫ Spec.map φ

private theorem comp_toAffine {S S' : Scheme.{0}} (g : S' ⟶ S) {R : CommRingCat.{0}}
    (φ : R ⟶ Γ(S, ⊤)) :
    g ≫ toAffine φ = toAffine (φ ≫ g.appTop) := by
  rw [toAffine, toAffine, Spec.map_comp, Scheme.toSpecΓ_naturality_assoc]

private theorem toAffine_eq {S : Scheme.{0}} {R : CommRingCat.{0}} (f : S ⟶ Spec R) :
    toAffine ((Scheme.ΓSpecIso R).inv ≫ f.appTop) = f := by
  rw [toAffine, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

private theorem toAffine_comp_SpecMap {S : Scheme.{0}} {R R' : CommRingCat.{0}} (φ : R ⟶ Γ(S, ⊤))
    (ψ : R' ⟶ R) : toAffine φ ≫ Spec.map ψ = toAffine (ψ ≫ φ) := by
  rw [toAffine, toAffine, Category.assoc, ← Spec.map_comp]

variable {k : Type} [Field k] {P : SmoothProductSystem k} (A : StandardSchemes P)

/- The ring map from the Laurent polynomials to the global functions on `S` given by a morphism
from `S` to a torus. -/
private def torusFunctions {S : SmoothScheme k} {m : ℕ} (t : S ⟶ A.torus m) :
    CommRingCat.of (torusRing k m) ⟶ Γ(S.scheme.left, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫ (t.left ≫ (A.torusIso m).hom).appTop

private theorem torusFunctions_comp {S S' : SmoothScheme k} {m : ℕ} (g : S' ⟶ S) (t : S ⟶ A.torus m)
    :
    torusFunctions A (g ≫ t) = torusFunctions A t ≫ g.left.appTop := by
  have h : (g ≫ t).left = g.left ≫ t.left := rfl
  rw [torusFunctions, torusFunctions, h, Category.assoc, Scheme.Hom.comp_appTop, Category.assoc]

private theorem torusFunctions_torusMap {S : SmoothScheme k} {m m' : ℕ} (t : S ⟶ A.torus m)
    (f : torusRing k m' →ₐ[k] torusRing k m) :
    torusFunctions A (t ≫ torusMap A f) = CommRingCat.ofHom f.toRingHom ≫ torusFunctions A t := by
  have h : (t ≫ torusMap A f).left ≫ (A.torusIso m').hom =
      (t.left ≫ (A.torusIso m).hom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
    change (t.left ≫ (A.torusIso m).hom ≫ Spec.map _ ≫ (A.torusIso m').inv) ≫ _ = _
    simp
  rw [torusFunctions, torusFunctions, h, Scheme.Hom.comp_appTop,
    Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem toAffine_torusFunctions {S : SmoothScheme k} {m : ℕ} (t : S ⟶ A.torus m) :
    toAffine (torusFunctions A t) = t.left ≫ (A.torusIso m).hom := toAffine_eq _

variable {n : ℕ} (j : Fin (n + 1)) (i : Fin n)

/- The ring map from `k[ℤⁿ][X]` to the global functions on `S` of the deformed quotient map, for a
morphism `t` from `S` to a torus and two functions `u` and `v` on `S`: it sends `X` to
`u * (x + y) + v * (1 + x * y)`, where `x` and `y` are the coordinates `j.succAbove i` and `j` of
`t`. -/
private def deformRing {S : SmoothScheme k} (t : S ⟶ A.torus (n + 1)) (u v : Γ(S.scheme.left, ⊤)) :
    Polynomial (torusRing k n) →+* Γ(S.scheme.left, ⊤) :=
  Polynomial.eval₂RingHom ((torusFunctions A t).hom.comp (coverBase j i).toRingHom)
    (u * torusFunctions A t (coordinate (j.succAbove i) + coordinate j) +
      v * torusFunctions A t (1 + coordinate (j.succAbove i) * coordinate j))

/- The deformed quotient map, for a morphism `t` from `S` to a torus and two functions `u` and `v`
on `S`: the morphism from `S` to the quotient of the torus by the transposition of two coordinates
`x` and `y` for which the coordinate `s` is `u * (x + y) + v * (1 + x * y)`, and the other
coordinates are those of the quotient map. -/
private def deformMap {S : SmoothScheme k} (t : S ⟶ A.torus (n + 1)) (u v : Γ(S.scheme.left, ⊤)) :
    S ⟶ quotientScheme A n :=
  Over.homMk (toAffine (CommRingCat.ofHom (deformRing A j i t u v))) (by
    change toAffine _ ≫ Spec.map _ = _
    rw [toAffine_comp_SpecMap, ← CommRingCat.ofHom_comp]
    have h : (deformRing A j i t u v).comp (algebraMap k (Polynomial (torusRing k n))) =
        (torusFunctions A t).hom.comp (algebraMap k (torusRing k (n + 1))) := by
      ext r
      simp only [deformRing, RingHom.comp_apply, IsScalarTower.algebraMap_apply k (torusRing k n)
        (Polynomial (torusRing k n)), Polynomial.algebraMap_eq, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      exact congrArg _ ((coverBase (k := k) j i).commutes r)
    rw [h, CommRingCat.ofHom_comp]
    change toAffine (_ ≫ torusFunctions A t) = _
    rw [← toAffine_comp_SpecMap, toAffine_torusFunctions, Category.assoc, ← A.torus_base]
    exact Over.w t)

private theorem comp_deformMap {S S' : SmoothScheme k} (g : S' ⟶ S) (t : S ⟶ A.torus (n + 1))
    (u v : Γ(S.scheme.left, ⊤)) :
    g ≫ deformMap A j i t u v = deformMap A j i (g ≫ t) (g.left.appTop u) (g.left.appTop v) := by
  apply Over.OverMorphism.ext
  change g.left ≫ toAffine _ = toAffine _
  rw [comp_toAffine]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    simp [deformRing, torusFunctions_comp]
  · simp [deformRing, torusFunctions_comp]

private theorem quotient_hom_ext {S : SmoothScheme k} {a b : S ⟶ quotientScheme A n}
    (h : a.left = b.left) : a = b := Over.OverMorphism.ext h

/- At the first end of the deformation one finds the quotient map. -/
private theorem deformMap_one_zero {S : SmoothScheme k} (t : S ⟶ A.torus (n + 1)) :
    deformMap A j i t 1 0 = t ≫ quotientMap A j i := by
  apply quotient_hom_ext
  change toAffine _ = t.left ≫ (quotientMap A j i).left
  rw [quotientMap_left, ← Category.assoc, ← toAffine_torusFunctions, toAffine_comp_SpecMap]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    simp [deformRing, coverMap_C]
  · simp [deformRing, coverMap_X]

/- The map on the indices of the coordinates which sends `j.succAbove i` to `j` and fixes the
others. The endomorphism of the torus which it gives sends the coordinate `j.succAbove i` to `1` and
the coordinate `j` to the product of the two. -/
private def collapse : Fin (n + 1) → Fin (n + 1) := Function.update id (j.succAbove i) j

/- The map on the indices of the coordinates which sends `j.succAbove i` to `j` and fixes the
others does not take the value `j.succAbove i`. -/
private theorem collapse_ne (l : Fin (n + 1)) : collapse j i l ≠ j.succAbove i := by
  unfold collapse
  by_cases h : l = j.succAbove i
  · subst h
    rw [Function.update_self]
    exact (Fin.succAbove_ne j i).symm
  · rwa [Function.update_of_ne h]

/- The map on the indices of the coordinates which sends `j.succAbove i` to `j` and fixes the
others, followed by the transposition of `j.succAbove i` and `j`, does not take the value `j`. -/
private theorem swap_collapse_ne (l : Fin (n + 1)) :
    Equiv.swap (j.succAbove i) j (collapse j i l) ≠ j := by
  intro h
  exact collapse_ne j i l ((Equiv.swap (j.succAbove i) j).injective
    (h.trans (Equiv.swap_apply_left _ _).symm))

private theorem coordinateRingMap_coordinate_of_ne {a b : ℕ} (ρ : Fin a → Fin b) (l : Fin b)
    (h : ∀ m, ρ m ≠ l) : coordinateRingMap (k := k) ρ (coordinate l) = 1 := by
  rw [coordinate, coordinateRingMap_single, AddMonoidAlgebra.one_def]
  congr 1
  funext m
  simp [h m]

private theorem coordinateRingMap_collapse_comp_coverBase :
    (coordinateRingMap (collapse j i)).comp (coverBase j i) = coverBase (k := k) j i := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    rw [AlgHom.comp_apply, coverBase_single, coordinateRingMap_single]
    congr 1
    funext l
    by_cases h : l = j.succAbove i
    · subst h
      simp [collapse, coverExponent]
    · rw [Function.comp_apply, collapse, Function.update_of_ne h, id_eq]
  · ext

private theorem coordinateRingMap_collapse_coordinate :
    coordinateRingMap (k := k) (collapse j i) (coordinate j) =
      coordinate (j.succAbove i) * coordinate j := by
  rw [coordinate, coordinateRingMap_single, coordinate, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext l
  by_cases h : l = j.succAbove i
  · subst h
    simp [collapse, Fin.succAbove_ne]
  · simp [collapse, Pi.single_apply, h]

/- At the second end of the deformation one finds the quotient map preceded by an endomorphism of
the torus which sends one coordinate to `1`. -/
private theorem deformMap_zero_one {S : SmoothScheme k} (t : S ⟶ A.torus (n + 1)) :
    deformMap A j i t 0 1 = t ≫ coordinateMap A (collapse j i) ≫ quotientMap A j i := by
  rw [← Category.assoc]
  apply quotient_hom_ext
  change toAffine _ = (t ≫ coordinateMap A (collapse j i)).left ≫ (quotientMap A j i).left
  rw [quotientMap_left, ← Category.assoc, ← toAffine_torusFunctions, toAffine_comp_SpecMap,
    coordinateMap_eq, torusFunctions_torusMap]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    simp only [deformRing, CommRingCat.hom_ofHom, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, CommRingCat.hom_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coverMap_C]
    exact congrArg _ (DFunLike.congr_fun (coordinateRingMap_collapse_comp_coverBase j i) r).symm
  · simp only [deformRing, CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, CommRingCat.hom_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingHom.comp_apply, coverMap_X, zero_mul, zero_add, one_mul]
    rw [map_add (coordinateRingMap (collapse j i)),
      coordinateRingMap_coordinate_of_ne _ _ (collapse_ne j i),
      coordinateRingMap_collapse_coordinate]

/-! ### Barycentric coordinates and the deformation over the interval -/

/- The barycentric coordinate functions on `S` of a morphism from `S` to an algebraic simplex. -/
private def simplexFunction {S : SmoothScheme k} {m : SimplexCategory} (θ : S ⟶ A.simplex.obj m)
    (l : Fin (m.len + 1)) : Γ(S.scheme.left, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ (θ.left ≫ (A.simplexIso m).hom).appTop) (simplexVariable k m.len l)

private theorem simplexFunction_comp {S S' : SmoothScheme k} {m : SimplexCategory} (g : S' ⟶ S)
    (θ : S ⟶ A.simplex.obj m) (l : Fin (m.len + 1)) :
    simplexFunction A (g ≫ θ) l = g.left.appTop (simplexFunction A θ l) := by
  have h : (g ≫ θ).left = g.left ≫ θ.left := rfl
  rw [simplexFunction, simplexFunction, h, Category.assoc, Scheme.Hom.comp_appTop]
  rfl

private theorem simplexFunction_map {S : SmoothScheme k} {m m' : SimplexCategory}
    (θ : S ⟶ A.simplex.obj m) (a : m ⟶ m') (l : Fin (m'.len + 1)) :
    simplexFunction A (θ ≫ A.simplex.map a) l =
      ∑ i : Fin (m.len + 1), if a.toOrderHom i = l then simplexFunction A θ i else 0 := by
  have h : (θ ≫ A.simplex.map a).left ≫ (A.simplexIso m').hom =
      (θ.left ≫ (A.simplexIso m).hom) ≫
        Spec.map (CommRingCat.ofHom (A.simplexMaps.map a).toRingHom) := by
    rw [← A.simplex_map, Category.assoc, Iso.hom_inv_id_assoc]
    exact Category.assoc _ _ _
  have h₁ : (Scheme.ΓSpecIso _).inv ≫ ((θ ≫ A.simplex.map a).left ≫ (A.simplexIso m').hom).appTop =
      CommRingCat.ofHom (A.simplexMaps.map a).toRingHom ≫ (Scheme.ΓSpecIso _).inv ≫
        (θ.left ≫ (A.simplexIso m).hom).appTop := by
    rw [h, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]
  have h₂ : simplexFunction A (θ ≫ A.simplex.map a) l =
      ((Scheme.ΓSpecIso _).inv ≫ (θ.left ≫ (A.simplexIso m).hom).appTop).hom
        (A.simplexMaps.map a (simplexVariable k m'.len l)) :=
    congrArg (fun φ : CommRingCat.of (simplexRing k m'.len) ⟶ Γ(S.scheme.left, ⊤) =>
      φ (simplexVariable k m'.len l)) h₁
  rw [h₂, A.simplexMaps.variable_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

private theorem simplexFunction_zero {S : SmoothScheme k} (θ : S ⟶ A.simplex.obj ⦋0⦌) :
    simplexFunction A θ (0 : Fin 1) = 1 := by
  have h : simplexVariable k 0 0 = 1 := by
    rw [simplexVariable, ← map_one (Ideal.Quotient.mk (simplexRelation k 0)), Ideal.Quotient.eq]
    apply Ideal.subset_span
    simp
  exact (congrArg (fun v => ((Scheme.ΓSpecIso (.of (simplexRing k 0))).inv ≫
    (θ.left ≫ (A.simplexIso ⦋0⦌).hom).appTop) v) h).trans (map_one (CommRingCat.Hom.hom _))

/- The barycentric coordinates of a morphism to the interval which factors through a vertex are `1`
at this vertex and `0` at the other one. -/
private theorem simplexFunction_const {S : SmoothScheme k} (θ : S ⟶ A.simplex.obj ⦋0⦌)
    (a : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (l : Fin 2) :
    simplexFunction A (θ ≫ A.simplex.map a) l = if a.toOrderHom 0 = l then 1 else 0 := by
  rw [simplexFunction_map]
  exact (Fin.sum_univ_one _).trans (by rw [simplexFunction_zero])

/- The deformation of the quotient map of a torus `T` by the transposition of two coordinates `x`
and `y`: the morphism from `Δ¹ × T` to the quotient for which the coordinate `s` is
`t₀ * (x + y) + t₁ * (1 + x * y)`, where `t₀` and `t₁` are the barycentric coordinates of `Δ¹`, and
the other coordinates are those of the quotient map. -/
private def deformation : P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1)) ⟶ quotientScheme A n :=
  deformMap A j i (P.geometry _ _).snd (simplexFunction A (P.geometry _ _).fst (0 : Fin 2))
    (simplexFunction A (P.geometry _ _).fst (1 : Fin 2))

private theorem comp_deformation {S : SmoothScheme k}
    (p : S ⟶ P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1))) :
    p ≫ deformation A j i = deformMap A j i (p ≫ (P.geometry _ _).snd)
      (simplexFunction A (p ≫ (P.geometry _ _).fst) (0 : Fin 2))
      (simplexFunction A (p ≫ (P.geometry _ _).fst) (1 : Fin 2)) := by
  rw [deformation, comp_deformMap, ← simplexFunction_comp, ← simplexFunction_comp]

/- At the vertex `0` of the interval, the deformation of the quotient map of a torus by the
transposition of two coordinates is the quotient map. -/
private theorem comp_deformation_of_eq_zero {S : SmoothScheme k}
    (p : S ⟶ P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1))) (θ : S ⟶ A.simplex.obj ⦋0⦌)
    (a : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (hp : p ≫ (P.geometry _ _).fst = θ ≫ A.simplex.map a)
    (ha : a.toOrderHom 0 = 0) :
    p ≫ deformation A j i = (p ≫ (P.geometry _ _).snd) ≫ quotientMap A j i := by
  rw [comp_deformation, hp, simplexFunction_const, simplexFunction_const, ha,
    ite_eq_left rfl, ite_eq_right zero_ne_one, deformMap_one_zero]

/- At the vertex `1` of the interval, the deformation of the quotient map of a torus by the
transposition of its coordinates `j.succAbove i` and `j` is the quotient map preceded by an
endomorphism of the torus, which sends the coordinate `j.succAbove i` to `1` and the coordinate `j`
to the product of the two. -/
private theorem comp_deformation_of_eq_one {S : SmoothScheme k}
    (p : S ⟶ P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1))) (θ : S ⟶ A.simplex.obj ⦋0⦌)
    (a : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (hp : p ≫ (P.geometry _ _).fst = θ ≫ A.simplex.map a)
    (ha : a.toOrderHom 0 = 1) :
    p ≫ deformation A j i =
      (p ≫ (P.geometry _ _).snd) ≫ coordinateMap A (collapse j i) ≫ quotientMap A j i := by
  rw [comp_deformation, hp, simplexFunction_const, simplexFunction_const, ha,
    ite_eq_right one_ne_zero, ite_eq_left rfl, deformMap_zero_one]

end MathlibExt.AlgebraicGeometry.MotivicTorusDeformation

end

/-! ## The result used in other modules -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicTorusTransposition MotivicTorusDeformation
open scoped Simplicial

variable {k : Type} [Field k] {P : SmoothProductSystem k}

-- Suppose `CorrespondenceLaws D G`. There is a finite correspondence `c` from the product of the
-- interval and a torus to this torus which, at one end of the interval, is the sum of the identity
-- and of the transposition of two coordinates and, at the other end, the sum of two coordinate maps
-- given by maps of indices which are not surjective.
public theorem exists_transposition_deformation (D : CompositionSystem k) (G : GraphSystem k)
    [CorrespondenceLaws D G] (A : StandardSchemes P) {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    ∃ (c : Cycles (P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1))) (A.torus (n + 1)))
      (ρ₁ ρ₂ : Fin (n + 1) → Fin (n + 1)), ¬ Function.Surjective ρ₁ ∧ ¬ Function.Surjective ρ₂ ∧
      ∀ (p : A.torus (n + 1) ⟶ P.obj (A.simplex.obj ⦋1⦌) (A.torus (n + 1)))
        (θ : A.torus (n + 1) ⟶ A.simplex.obj ⦋0⦌) (a : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌),
        p ≫ (P.geometry _ _).fst = θ ≫ A.simplex.map a → p ≫ (P.geometry _ _).snd = 𝟙 _ →
        (a.toOrderHom 0 = 0 → composeCycles D (graphCycle G p) c =
          graphCycle G (𝟙 _) + graphCycle G (coordinateMap A (Equiv.swap (j.succAbove i) j))) ∧
        (a.toOrderHom 0 = 1 → composeCycles D (graphCycle G p) c =
          graphCycle G (coordinateMap A ρ₁) + graphCycle G (coordinateMap A ρ₂)) := by
  obtain ⟨t, ht⟩ := exists_transfer D G (quotientMap A j i)
    (Set.range_eq_univ.1 (range_quotientMap A j i)) (residueDegree_quotientMap_le A j i _)
    (coordinateMap A (Equiv.swap (j.succAbove i) j)) (swap_comp_self A _ _)
    (swap_comp_quotientMap A j i) (exists_swap_ne A j i)
    fun _ _ a c h => eq_or_eq_of_comp_quotientMap_eq A j i a c h
  refine ⟨composeCycles D (graphCycle G (deformation A j i)) t, collapse j i,
    Equiv.swap (j.succAbove i) j ∘ collapse j i, fun h => ?_, fun h => ?_, fun p θ a hp hp' =>
      ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨l, hl⟩ := h (j.succAbove i)
    exact collapse_ne j i l hl
  · obtain ⟨l, hl⟩ := h j
    exact swap_collapse_ne j i l hl
  · rw [← CorrespondenceLaws.assoc (D := D) (G := G), ← CorrespondenceLaws.graph_comp (D := D),
      comp_deformation_of_eq_zero A j i p θ a hp ha, hp', Category.id_comp, ht]
  · have h : coordinateMap A (collapse j i) ≫ coordinateMap A (Equiv.swap (j.succAbove i) j) =
        coordinateMap A (Equiv.swap (j.succAbove i) j ∘ collapse j i) := by
      rw [coordinateMap_eq, coordinateMap_eq,
        WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted.torusMap_comp, coordinateMap_eq]
      congr 1
      exact (AddMonoidAlgebra.mapDomainAlgHom_comp _ _).symm
    rw [← CorrespondenceLaws.assoc (D := D) (G := G), ← CorrespondenceLaws.graph_comp (D := D),
      comp_deformation_of_eq_one A j i p θ a hp ha, hp', Category.id_comp,
      CorrespondenceLaws.graph_comp (D := D), CorrespondenceLaws.assoc (D := D) (G := G), ht,
      CorrespondenceLaws.add_right (D := D) (G := G), ← CorrespondenceLaws.graph_comp (D := D),
      ← CorrespondenceLaws.graph_comp (D := D), Category.comp_id, h]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal
