/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import MathlibExt.RingTheory.Polynomial.AdjoinRootTensorProduct

/-!
# Greatest common divisors from Chinese remainder coordinates

Let `f = ∏ i, g i` be a product of distinct monic irreducible polynomials over a field `F`. The
Chinese remainder isomorphism `AdjoinRoot.prodAlgEquiv` sends a class `α` in `F[X]/(f)` to its
coordinates in the fields `F[X]/(g i)`. The monic greatest common divisor of `f` and any
representative of `α` is the product of the `g i` at which the coordinate of `α` is zero.

## Main statements

* `Polynomial.pairwise_isCoprime_of_monic_of_irreducible`: distinct monic irreducible polynomials
  are pairwise coprime.
* `AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero`: the greatest common divisor
  read off from the zero coordinates, with the criteria for it to be `1`, `f` or neither.
-/

public section

open Polynomial

namespace Polynomial

/-- **Distinct monic irreducible polynomials are pairwise coprime.** Let $F$ be a field and let
$(g_i)_{i \in \iota}$ be a family of monic irreducible polynomials in $F[X]$, indexed by any type,
with $g_i \ne g_j$ for $i \ne j$. Then for all $i \ne j$ there are $a, b \in F[X]$ with
$a g_i + b g_j = 1$. -/
theorem pairwise_isCoprime_of_monic_of_irreducible {F ι : Type*} [Field F] {g : ι → F[X]}
    (hmonic : ∀ i, (g i).Monic) (hirr : ∀ i, Irreducible (g i)) (hinj : Function.Injective g) :
    Pairwise fun i j ↦ IsCoprime (g i) (g j) := fun i j hij ↦
  (hirr i).coprime_iff_not_dvd.mpr fun hdvd ↦ hij <| hinj <|
    eq_of_monic_of_associated (hmonic i) (hmonic j) ((hirr i).associated_of_dvd (hirr j) hdvd)

end Polynomial

namespace AdjoinRoot

/-- **Identifying a gcd with a square-free modulus from zero Chinese remainder coordinates.** Let
$F$ be a field and let $f = \prod_{i \in \iota} f_i$ be the product of a finite family of distinct
monic irreducible polynomials in $F[X]$; the empty family, with $f = 1$, is allowed. Let
$\theta \colon F[X]/(f) \to \prod_i F[X]/(f_i)$ be the Chinese remainder isomorphism, which reduces
a representative modulo each $f_i$. Let $\alpha \in F[X]/(f)$ have coordinates
$\theta(\alpha) = (\alpha_i)_i$, and let $h \in F[X]$ be any polynomial representing $\alpha$
modulo $f$, such as the one of degree below $\deg f$; $h = 0$ is allowed. Then the monic greatest
common divisor of $h$ and $f$ is
$$\gcd(h, f) = \prod_{i \,:\, \alpha_i = 0} f_i.$$
Moreover:

* $\gcd(h, f) = 1$ if and only if $\alpha_i \ne 0$ for every $i$;
* $\gcd(h, f) = f$ if and only if $\alpha_i = 0$ for every $i$;
* $\gcd(h, f)$ is neither $1$ nor $f$ if and only if some $\alpha_i$ is zero and some $\alpha_j$ is
  nonzero.

Here the monic greatest common divisor is the normalization (the monic associate) of the Euclidean
greatest common divisor.

Source: [V. Shoup, *A Computational Introduction to Number Theory and Algebra*
(version 2, §20.4.2, pp. 532 and 536)][shoup2008ntb] (not read; unverified). -/
theorem normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] (f : ι → F[X]) (hmonic : ∀ i, (f i).Monic)
    (hirr : ∀ i, Irreducible (f i)) (hinj : Function.Injective f)
    (α : AdjoinRoot (∏ i, f i)) (h : F[X]) (hα : AdjoinRoot.mk (∏ i, f i) h = α)
    [DecidablePred fun i ↦ prodAlgEquiv f
      (pairwise_isCoprime_of_monic_of_irreducible hmonic hirr hinj) α i = 0] :
    let θ := prodAlgEquiv f (pairwise_isCoprime_of_monic_of_irreducible hmonic hirr hinj)
    let d := normalize (EuclideanDomain.gcd h (∏ i, f i))
    d = ∏ i with θ α i = 0, f i ∧
      (d = 1 ↔ ∀ i, θ α i ≠ 0) ∧
      (d = ∏ i, f i ↔ ∀ i, θ α i = 0) ∧
      (d ≠ 1 ∧ d ≠ ∏ i, f i ↔ (∃ i, θ α i = 0) ∧ ∃ j, θ α j ≠ 0) := by
  intro θ d
  have hcop := pairwise_isCoprime_of_monic_of_irreducible hmonic hirr hinj
  -- The coordinate at `i` is zero exactly when `f i` divides the representative.
  have hzero (i : ι) : θ α i = 0 ↔ f i ∣ h := by
    rw [← hα, prodAlgEquiv_mk, AdjoinRoot.mk_eq_zero]
  have hdvd (i : ι) : f i ∣ d ↔ θ α i = 0 := by
    rw [hzero, dvd_normalize_iff]
    exact ⟨fun hi ↦ hi.trans (EuclideanDomain.gcd_dvd_left _ _), fun hi ↦
      EuclideanDomain.dvd_gcd hi (Finset.dvd_prod_of_mem f (Finset.mem_univ i))⟩
  have hd : d ∣ ∏ i, f i := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hformula : d = ∏ i with θ α i = 0, f i := by
    have hmon : (∏ i with θ α i = 0, f i).Monic := monic_prod_of_monic _ _ fun i _ ↦ hmonic i
    have h₁ : (∏ i with θ α i = 0, f i) ∣ d :=
      Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij)
        fun i hi ↦ (hdvd i).mpr (Finset.mem_filter.mp hi).2
    -- The factors with nonzero coordinate are coprime to the gcd, so they can be cancelled.
    have h₂ : d ∣ ∏ i with θ α i = 0, f i := by
      refine IsCoprime.dvd_of_dvd_mul_right (z := ∏ i with ¬θ α i = 0, f i) ?_
        (by rwa [Finset.prod_filter_mul_prod_filter_not])
      exact IsCoprime.prod_right fun i hi ↦ ((hirr i).coprime_iff_not_dvd.mpr
        fun hi' ↦ (Finset.mem_filter.mp hi).2 ((hdvd i).mp hi')).symm
    exact dvd_antisymm_of_normalize_eq (normalize_idem _) hmon.normalize_eq_self h₂ h₁
  have hone : d = 1 ↔ ∀ i, θ α i ≠ 0 := by
    refine ⟨fun h1 i hi ↦ (hirr i).not_isUnit (isUnit_of_dvd_one (h1 ▸ (hdvd i).mpr hi)),
      fun hne ↦ ?_⟩
    rw [hformula, Finset.filter_false_of_mem fun i _ ↦ hne i, Finset.prod_empty]
  have hall : d = ∏ i, f i ↔ ∀ i, θ α i = 0 := by
    refine ⟨fun hf i ↦ (hdvd i).mp (hf ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)),
      fun hz ↦ ?_⟩
    rw [hformula, Finset.filter_true_of_mem fun i _ ↦ hz i]
  refine ⟨hformula, hone, hall, ?_⟩
  rw [ne_eq, ne_eq, hone, hall]
  push Not
  rfl

end AdjoinRoot
