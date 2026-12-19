/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.CoprimeOperatorQuotientEquiv
public import MathlibExt.LinearAlgebra.CoprimeOperatorKernelEquiv

/-!
# Semilinear naturality of coprime operator decompositions

Let $M$ and $N$ be modules over rings $R$ and $R'$, let $\tau:R\to R'$ be a ring
map, and let $\rho,\sigma$ represent a commutative ring $S$ by coefficient-linear
operators. An original $\tau$-semilinear map intertwining those operators induces
maps of their image quotients and kernels. These computed maps commute with the
canonical Chinese remainder and primary-kernel equivalences.

Source: derived here.
-/

@[expose] public section

noncomputable section

namespace LinearMap.CoprimeOperators

universe uR uR' uS uM uN

variable {R : Type uR} [Ring R] {R' : Type uR'} [Ring R']
variable {S : Type uS} [CommRing S]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R' N]
variable {τ : R →+* R'} (ρ : S →+* Module.End R M) (σ : S →+* Module.End R' N)
variable (f : M →ₛₗ[τ] N) (hf : ∀ s x, f (ρ s x) = σ s (f x))

/-- **The original semilinear map on operator-image quotients.** For
representations $\rho,\sigma$ of a commutative ring and a $\tau$-semilinear
intertwiner $f:M\to N$, send $[x]\in Q_p(\rho)$ to $[f(x)]\in Q_p(\sigma)$.
The given intertwining law carries the original image into the target image.

Source: derived here.
-/
def quotientTransport (p : S) : quotient ρ p →ₛₗ[τ] quotient σ p :=
  (image ρ p).mapQ (image σ p) f (by
    rintro x ⟨y, rfl⟩
    exact ⟨f y, (hf p y).symm⟩)

/-- **Quotient transport retains the original representative.** For original
representations $\rho,\sigma$, a semilinear intertwiner $f$ and $x\in M$, the
induced quotient map reads $[f(x)]$ from $[x]$.

Source: derived here.
-/
@[simp] theorem quotientTransport_mk (p : S) (x : M) :
    quotientTransport ρ σ f hf p ((image ρ p).mkQ x) = (image σ p).mkQ (f x) := rfl

/-- **The actual transport of a quotient pair.** For representations
$\rho,\sigma$ and a semilinear intertwiner $f$, apply the induced quotient maps
separately to $Q_p(\rho)\times Q_q(\rho)$. The result is a $\tau$-semilinear map
into the corresponding target quotient pair.

Source: derived here.
-/
def quotientProductTransport (p q : S) :
    quotient ρ p × quotient ρ q →ₛₗ[τ] quotient σ p × quotient σ q where
  toFun ξ := (quotientTransport ρ σ f hf p ξ.1, quotientTransport ρ σ f hf q ξ.2)
  map_add' ξ η := by
    apply Prod.ext
    · exact map_add (quotientTransport ρ σ f hf p) _ _
    · exact map_add (quotientTransport ρ σ f hf q) _ _
  map_smul' a ξ := by
    apply Prod.ext
    · exact (quotientTransport ρ σ f hf p).map_smul' _ _
    · exact (quotientTransport ρ σ f hf q).map_smul' _ _

/-- **The original Chinese remainder maps commute with semilinear transport.**
For representations $\rho,\sigma$ and an actual semilinear intertwiner $f$, the
canonical map $Q_{pq}\to Q_p\times Q_q$ commutes with the computed quotient
transports. Coprimality is not needed for this square.

Source: derived here.
-/
theorem quotientMap_naturality (p q : S) :
    (quotientMap σ p q).comp (quotientTransport ρ σ f hf (p * q)) =
      (quotientProductTransport ρ σ f hf p q).comp (quotientMap ρ p q) := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨x, rfl⟩ := (image ρ (p * q)).mkQ_surjective ξ
  rfl

/-- **The canonical Chinese remainder equivalences commute with semilinear
transport.** For representations $\rho,\sigma$, an original semilinear
intertwiner $f$ and coprime $p,q$, the two routes from $Q_{pq}(\rho)$ to
$Q_p(\sigma)\times Q_q(\sigma)$ agree on every original quotient class.

Source: derived here.
-/
theorem quotientEquiv_naturality (p q : S) (h : IsCoprime p q)
    (ξ : quotient ρ (p * q)) :
    quotientEquiv σ p q h (quotientTransport ρ σ f hf (p * q) ξ) =
      quotientProductTransport ρ σ f hf p q (quotientEquiv ρ p q h ξ) :=
  DFunLike.congr_fun (quotientMap_naturality ρ σ f hf p q) ξ

/-- **The original semilinear map on operator kernels.** For
representations $\rho,\sigma$ and a semilinear intertwiner $f:M\to N$, the same
underlying function gives $K_p(\rho)\to K_p(\sigma)$. Its membership proof uses
only the given operator-intertwining law.

Source: derived here.
-/
def kernelTransport (p : S) : kernel ρ p →ₛₗ[τ] kernel σ p where
  toFun ξ := ⟨f ξ, by
    change σ p (f ξ) = 0
    rw [← hf p ξ, ξ.property, map_zero]⟩
  map_add' ξ η := by
    apply Subtype.ext
    change f ((ξ : M) + (η : M)) = f ξ + f η
    exact map_add f _ _
  map_smul' a ξ := by
    apply Subtype.ext
    change f (a • (ξ : M)) = τ a • f ξ
    exact f.map_smul' _ _

/-- **Kernel transport retains the original value.** For representations
$\rho,\sigma$ and an original semilinear intertwiner $f$, the value in $N$ of a
transported kernel element is exactly $f(x)$.

Source: derived here.
-/
@[simp] theorem kernelTransport_val (p : S) (ξ : kernel ρ p) :
    (kernelTransport ρ σ f hf p ξ : N) = f ξ := rfl

/-- **The actual transport of a primary-kernel pair.** For original
representations $\rho,\sigma$ and a semilinear intertwiner $f$, apply the
computed kernel transports separately to $K_p\times K_q$.

Source: derived here.
-/
def kernelProductTransport (p q : S) :
    kernel ρ p × kernel ρ q →ₛₗ[τ] kernel σ p × kernel σ q where
  toFun ξ := (kernelTransport ρ σ f hf p ξ.1, kernelTransport ρ σ f hf q ξ.2)
  map_add' ξ η := by
    apply Prod.ext
    · exact map_add (kernelTransport ρ σ f hf p) _ _
    · exact map_add (kernelTransport ρ σ f hf q) _ _
  map_smul' a ξ := by
    apply Prod.ext
    · exact (kernelTransport ρ σ f hf p).map_smul' _ _
    · exact (kernelTransport ρ σ f hf q).map_smul' _ _

/-- **Original kernel addition commutes with semilinear transport.** For
representations $\rho,\sigma$ and a semilinear intertwiner $f$, transporting a
sum of primary kernel elements equals the sum of their actual transported
values. Coprimality is not needed for this square.

Source: derived here.
-/
theorem kernelJoin_naturality (p q : S) :
    (kernelTransport ρ σ f hf (p * q)).comp (kernelJoin ρ p q) =
      (kernelJoin σ p q).comp (kernelProductTransport ρ σ f hf p q) := by
  apply LinearMap.ext
  intro ξ
  apply Subtype.ext
  change f ((ξ.1 : M) + (ξ.2 : M)) = f ξ.1 + f ξ.2
  exact map_add f _ _

/-- **The canonical primary-kernel equivalences commute with semilinear
transport.** For original representations $\rho,\sigma$, a semilinear
intertwiner $f$ and coprime $p,q$, the two actual transports of every element
of $K_{pq}(\rho)$ agree in $K_p(\sigma)\times K_q(\sigma)$.

Source: derived here.
-/
theorem kernelEquiv_naturality (p q : S) (h : IsCoprime p q)
    (ξ : kernel ρ (p * q)) :
    kernelEquiv σ p q h (kernelTransport ρ σ f hf (p * q) ξ) =
      kernelProductTransport ρ σ f hf p q (kernelEquiv ρ p q h ξ) := by
  apply (kernelEquiv σ p q h).symm.injective
  rw [LinearEquiv.symm_apply_apply, kernelEquiv_symm_apply]
  have hh := DFunLike.congr_fun (kernelJoin_naturality ρ σ f hf p q)
    (kernelEquiv ρ p q h ξ)
  simpa only [← kernelEquiv_symm_apply ρ p q h, LinearEquiv.symm_apply_apply] using hh

end LinearMap.CoprimeOperators
