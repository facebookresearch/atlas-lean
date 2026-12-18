/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorQuotient

/-!
# Canonical Chinese remainder equivalences for operator quotients

For an $R$-module $M$ and a commutative-ring representation
$\rho:S\to\operatorname{End}_R(M)$, coprime $p,q\in S$ give the canonical linear
equivalence $Q_{pq}\simeq Q_p\times Q_q$. Its forward map is the original pair
of quotient projections. Every actual Bezout identity computes the same
inverse, so changing the coefficients does not change the resulting map.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uS uM

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (ρ : S →+* Module.End R M)

/-- **The linear equivalence from a given Bezout identity.** For an $R$-module
$M$, a representation $\rho:S\to\operatorname{End}_R(M)$ and $up+vq=1$, the
original Chinese remainder map and the computed joining map form an actual
$R$-linear equivalence $Q_{pq}\simeq Q_p\times Q_q$.

Source: derived here.
-/
def quotientEquivOfBezout (p q u v : S) (h : u * p + v * q = 1) :
    quotient ρ (p * q) ≃ₗ[R] quotient ρ p × quotient ρ q where
  toLinearMap := quotientMap ρ p q
  invFun := join ρ p q u v
  left_inv := join_quotientMap ρ p q u v h
  right_inv := quotientMap_join ρ p q u v h

/-- **The canonical equivalence from coprimality.** For an $R$-module $M$,
where $R$ may be noncommutative, a representation
$\rho:S\to\operatorname{End}_R(M)$ and coprime $p,q\in S$, the actual original
quotient map is bijective and hence defines $Q_{pq}\simeq Q_p\times Q_q$.

Source: derived here.
-/
def quotientEquiv (p q : S) (h : IsCoprime p q) :
    quotient ρ (p * q) ≃ₗ[R] quotient ρ p × quotient ρ q :=
  LinearEquiv.ofBijective (quotientMap ρ p q)
    ⟨quotientMap_injective ρ p q h, quotientMap_surjective ρ p q h⟩

/-- **The canonical map retains both original projections.** For an original
representation $\rho$ and coprime $p,q$, the linear equivalence has forward map
$Q_{pq}\to Q_p\times Q_q$ given by the original quotient projections.

Source: derived here.
-/
@[simp] theorem quotientEquiv_apply (p q : S) (h : IsCoprime p q)
    (ξ : quotient ρ (p * q)) : quotientEquiv ρ p q h ξ = quotientMap ρ p q ξ := rfl

/-- **Every actual Bezout identity computes the canonical inverse.** For a
representation $\rho$, coprime $p,q$ and any $up+vq=1$, the inverse of the
canonical equivalence is the computed joining map on every quotient pair.

Source: derived here.
-/
theorem quotientEquiv_symm_apply (p q : S) (h : IsCoprime p q)
    (u v : S) (huv : u * p + v * q = 1) (ξ : quotient ρ p × quotient ρ q) :
    (quotientEquiv ρ p q h).symm ξ = join ρ p q u v ξ := by
  apply (quotientEquiv ρ p q h).injective
  rw [LinearEquiv.apply_symm_apply, quotientEquiv_apply]
  exact (quotientMap_join ρ p q u v huv ξ).symm

/-- **Changing Bezout coefficients preserves the actual joining map.** For
an original representation $\rho$ and identities $up+vq=1=u'p+v'q$, both
computed joining maps $Q_p\times Q_q\to Q_{pq}$ are equal.

Source: derived here.
-/
theorem join_independent (p q u v u' v' : S)
    (h : u * p + v * q = 1) (h' : u' * p + v' * q = 1) :
    join ρ p q u v = join ρ p q u' v' := by
  apply LinearMap.ext
  intro ξ
  apply quotientMap_injective ρ p q ⟨u, v, h⟩
  rw [quotientMap_join ρ p q u v h, quotientMap_join ρ p q u' v' h']

end LinearMap.CoprimeOperators
