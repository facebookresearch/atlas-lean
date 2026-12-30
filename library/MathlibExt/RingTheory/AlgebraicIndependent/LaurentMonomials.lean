/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Laurent monomials in algebraically independent elements are linearly independent

Let `t i` be elements of a field `L`, algebraically independent over a commutative ring `R`. The
Laurent monomials in the `t i`, that is, the products of finitely many integral powers of the
`t i`, are linearly independent over `R`.

## Main results

* `AlgebraicIndependent.linearIndependent_finsuppProd_zpow`: the statement for any family.
* `AlgebraicIndependent.linearIndependent_prod_zpow`: the statement for a finite family, with
  exponents given by functions.
-/

public section

open MvPolynomial

namespace AlgebraicIndependent

variable {ι R L : Type*} [CommRing R] [Field L] [Algebra R L] {t : ι → L}

/-- **Linear independence of Laurent monomials.** If the elements `t i` of a field are
algebraically independent over `R`, then the products of integral powers of the `t i`, indexed by
the finitely supported exponents, are linearly independent over `R`. -/
theorem linearIndependent_finsuppProd_zpow (ht : AlgebraicIndependent R t) :
    LinearIndependent R (fun u : ι →₀ ℤ ↦ u.prod fun i n ↦ t i ^ n) := by
  classical
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  -- Multiplying by one monomial makes the exponents of the finitely many monomials natural numbers.
  let v : ι →₀ ℕ := ∑ u ∈ s, u.mapRange Int.natAbs rfl
  have hv (u : s) (i : ι) : 0 ≤ (v i : ℤ) + u.val i := by
    have h : (u.val i).natAbs ≤ v i := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun u : ι →₀ ℤ ↦ (u.mapRange Int.natAbs rfl) i)
        (fun _ _ ↦ Nat.zero_le _) u.property
    omega
  let d (u : s) : ι →₀ ℕ := (v.mapRange (Nat.cast : ℕ → ℤ) rfl + u.val).mapRange Int.toNat rfl
  have hd (u : s) (i : ι) : (d u i : ℤ) = v i + u.val i := Int.toNat_of_nonneg (hv u i)
  have hinj : Function.Injective d := fun u u' h ↦ Subtype.ext (Finsupp.ext fun i ↦ by
    have := hd u i
    rw [h, hd u' i] at this
    exact (add_left_cancel this).symm)
  let φ := (aeval t : MvPolynomial ι R →ₐ[R] L).toLinearMap
  have h := ((basisMonomials ι R).linearIndependent.map' φ
    (LinearMap.ker_eq_bot.mpr ht)).comp d hinj
  apply LinearIndependent.of_comp (LinearMap.mul R L (v.prod fun i n ↦ t i ^ n))
  convert h using 1
  funext u
  change (v.prod fun i n ↦ t i ^ n) * (u.val.prod fun i n ↦ t i ^ n) = φ (basisMonomials ι R (d u))
  rw [coe_basisMonomials]
  change _ = aeval t (monomial (d u) (1 : R))
  rw [aeval_monomial, map_one, one_mul]
  let T := v.support ∪ u.val.support ∪ (d u).support
  rw [Finsupp.prod_of_support_subset v (s := T) (by grind) _ (by simp),
    Finsupp.prod_of_support_subset u.val (s := T) (by grind) _ (by simp),
    Finsupp.prod_of_support_subset (d u) (s := T) (by grind) _ (by simp), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_natCast, ← zpow_natCast, hd, zpow_add₀ (ht.ne_zero i)]

/-- **Linear independence of Laurent monomials in finitely many elements.** If finitely many
elements `t i` of a field are algebraically independent over `R`, then the products
`∏ i, t i ^ u i`, for the functions `u` with integral values, are linearly independent over `R`. -/
theorem linearIndependent_prod_zpow [Fintype ι] (ht : AlgebraicIndependent R t) :
    LinearIndependent R (fun u : ι → ℤ ↦ ∏ i, t i ^ u i) := by
  convert ht.linearIndependent_finsuppProd_zpow.comp _ Finsupp.equivFunOnFinite.symm.injective
    using 1
  funext u
  exact (Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm u) (fun i n ↦ t i ^ n)
    fun i ↦ zpow_zero _).symm

end AlgebraicIndependent
