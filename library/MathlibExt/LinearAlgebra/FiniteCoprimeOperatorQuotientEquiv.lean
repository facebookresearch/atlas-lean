/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorQuotient

/-!
# Canonical finite Chinese remainder equivalences and recursive inverses

For a finite pairwise-coprime family in a commutative-ring representation on an
$R$-module, the original finite quotient map is an $R$-linear equivalence into
the native finite product of factor quotients. At every successor length, its
inverse is computed by the tail inverse followed by the original binary Bezout
joining map. Both finite round trips and the original component readings hold.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The canonical finite Chinese remainder equivalence.** For an original
representation $\rho$ and finite pairwise-coprime labels $p_i$, the actual
original quotient map gives $Q_{\prod_i p_i}\simeq\prod_i Q_{p_i}$ as $R$-modules.

Source: derived here.
-/
def finiteQuotientEquiv {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    quotient ρ (∏ i, p i) ≃ₗ[R] ((i : Fin n) → quotient ρ (p i)) :=
  LinearEquiv.ofBijective (finiteQuotientMap ρ p)
    ⟨finiteQuotientMap_injective ρ p h, finiteQuotientMap_surjective ρ p h⟩

/-- **The canonical finite equivalence retains the original quotient map.**
For a representation $\rho$ and pairwise-coprime finite labels, its forward
map is exactly the computed original finite quotient map.

Source: derived here.
-/
@[simp] theorem finiteQuotientEquiv_apply {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (ξ : quotient ρ (∏ i, p i)) :
    finiteQuotientEquiv ρ p h ξ = finiteQuotientMap ρ p ξ := rfl

/-- **The actual successor-product arithmetic comparison.** For labels on
$\operatorname{Fin}(n+1)$, identify the quotient of $p_0\prod_jp_{j+1}$ with
that of the original product using the identity on the underlying module.

Source: derived here.
-/
def successorProductQuotientMap {n : ℕ} (p : Fin (n + 1) → S) :
    quotient ρ (p 0 * ∏ j : Fin n, p j.succ) →ₗ[R] quotient ρ (∏ i, p i) :=
  (image ρ (p 0 * ∏ j : Fin n, p j.succ)).mapQ
    (image ρ (∏ i, p i)) LinearMap.id (by rw [Fin.prod_univ_succ])

/-- **The successor comparison retains every original representative.** For
finite labels $p_i$ and $x\in M$, the arithmetic comparison sends $[x]$ to $[x]$.

Source: derived here.
-/
@[simp] theorem successorProductQuotientMap_mk {n : ℕ} (p : Fin (n + 1) → S) (x : M) :
    successorProductQuotientMap ρ p
        ((image ρ (p 0 * ∏ j : Fin n, p j.succ)).mkQ x) =
      (image ρ (∏ i, p i)).mkQ x := rfl

/-- **The actual first reading of a successor product.** For finite labels,
the first finite quotient coordinate is the first original binary quotient
coordinate after the successor arithmetic comparison.

Source: derived here.
-/
theorem finiteQuotientMap_successor_first {n : ℕ} (p : Fin (n + 1) → S)
    (ξ : quotient ρ (p 0 * ∏ j : Fin n, p j.succ)) :
    finiteQuotientMap ρ p (successorProductQuotientMap ρ p ξ) 0 =
      (quotientMap ρ (p 0) (∏ j : Fin n, p j.succ) ξ).1 := by
  obtain ⟨x, rfl⟩ := (image ρ (p 0 * ∏ j : Fin n, p j.succ)).mkQ_surjective ξ
  rfl

/-- **The actual tail readings of a successor product.** For finite labels,
every successor coordinate of the finite quotient map is the corresponding
finite-tail reading of the second original binary quotient coordinate.

Source: derived here.
-/
theorem finiteQuotientMap_successor_tail {n : ℕ} (p : Fin (n + 1) → S)
    (ξ : quotient ρ (p 0 * ∏ j : Fin n, p j.succ)) (j : Fin n) :
    finiteQuotientMap ρ p (successorProductQuotientMap ρ p ξ) j.succ =
      finiteQuotientMap ρ (fun k : Fin n => p k.succ)
        (quotientMap ρ (p 0) (∏ k : Fin n, p k.succ) ξ).2 j := by
  obtain ⟨x, rfl⟩ := (image ρ (p 0 * ∏ j : Fin n, p j.succ)).mkQ_surjective ξ
  rfl

/-- **The explicit inverse step from original Bezout coefficients.** For
pairwise-coprime labels $p_i$ on $\operatorname{Fin}(n+1)$, first invert the
actual tail quotient readings and then join that class with the first reading
using $up_0+v\prod_jp_{j+1}=1$. The construction uses native finite products.

Source: derived here.
-/
def finiteInverseStep {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S) :
    ((i : Fin (n + 1)) → quotient ρ (p i)) →ₗ[R] quotient ρ (∏ i, p i) where
  toFun ξ := successorProductQuotientMap ρ p
    (join ρ (p 0) (∏ j : Fin n, p j.succ) u v
      (ξ 0, (finiteQuotientEquiv ρ (fun j : Fin n => p j.succ)
        (pairwise_tail p h)).symm (fun j => ξ j.succ)))
  map_add' ξ η := by
    simp only [map_add]
    rfl
  map_smul' a ξ := by
    simp only [map_smul]
    rfl

/-- **Reading the explicit inverse step returns every original finite class.**
For pairwise-coprime labels and an actual successor Bezout identity, the
finite quotient map after the computed inverse step is the identity on the
native finite product of all factor quotient classes.

Source: derived here.
-/
theorem finiteQuotientMap_inverseStep {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (huv : u * p 0 + v * (∏ j : Fin n, p j.succ) = 1)
    (ξ : (i : Fin (n + 1)) → quotient ρ (p i)) :
    finiteQuotientMap ρ p (finiteInverseStep ρ p h u v ξ) = ξ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change finiteQuotientMap ρ p (successorProductQuotientMap ρ p _) 0 = _
    rw [finiteQuotientMap_successor_first, quotientMap_join ρ _ _ u v huv]
  · change finiteQuotientMap ρ p (successorProductQuotientMap ρ p _) j.succ = _
    rw [finiteQuotientMap_successor_tail, quotientMap_join ρ _ _ u v huv]
    simpa only [finiteQuotientEquiv_apply] using congrFun
      ((finiteQuotientEquiv ρ (fun k : Fin n => p k.succ)
        (pairwise_tail p h)).apply_symm_apply (fun k => ξ k.succ)) j

/-- **The computed inverse step returns the original product quotient class.**
For pairwise-coprime labels and a successor Bezout identity, the inverse step
after the actual finite quotient map is the identity on the original quotient.

Source: derived here.
-/
theorem finiteInverseStep_quotientMap {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (huv : u * p 0 + v * (∏ j : Fin n, p j.succ) = 1)
    (ξ : quotient ρ (∏ i, p i)) :
    finiteInverseStep ρ p h u v (finiteQuotientMap ρ p ξ) = ξ := by
  apply finiteQuotientMap_injective ρ p h
  rw [finiteQuotientMap_inverseStep ρ p h u v huv]

/-- **The canonical finite inverse is the explicit recursive joining map.**
For pairwise-coprime finite labels and any successor Bezout coefficients,
the inverse of the canonical equivalence agrees with the actual inverse step
on every native finite product of factor quotient classes.

Source: derived here.
-/
theorem finiteQuotientEquiv_symm_step {n : ℕ} (p : Fin (n + 1) → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (u v : S)
    (huv : u * p 0 + v * (∏ j : Fin n, p j.succ) = 1)
    (ξ : (i : Fin (n + 1)) → quotient ρ (p i)) :
    (finiteQuotientEquiv ρ p h).symm ξ = finiteInverseStep ρ p h u v ξ := by
  apply (finiteQuotientEquiv ρ p h).injective
  rw [LinearEquiv.apply_symm_apply, finiteQuotientEquiv_apply]
  exact (finiteQuotientMap_inverseStep ρ p h u v huv ξ).symm

end LinearMap.CoprimeOperators
