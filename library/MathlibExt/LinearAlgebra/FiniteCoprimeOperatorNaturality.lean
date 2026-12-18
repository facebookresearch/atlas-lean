/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorKernelEquiv
public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorQuotientEquiv
public import MathlibExt.LinearAlgebra.CoprimeOperatorNaturality

/-!
# Semilinear naturality of actual finite primary and quotient decompositions

Let $\rho:S\to\operatorname{End}_R(M)$ and
$\sigma:S\to\operatorname{End}_{R'}(N)$ represent a commutative ring.
A semilinear map $f:M\to N$ intertwining every operator induces the original
maps on all primary kernels and image quotients. Finite primary addition and
finite Chinese remainder readings commute with these maps. Their canonical
equivalences and inverses therefore commute as well when the labels are
pairwise coprime. Exactness and faithfulness of $f$ are not required.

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

/-- **Actual semilinear transport of a finite primary family.** For
representations $\rho,\sigma$ and an intertwining $\tau$-semilinear map $f$,
apply the original kernel transport separately to every component
$x_i\in\ker\rho(p_i)$. The underlying target component is $f(x_i)$.

Source: derived here.
-/
def finiteKernelProductTransport {n : ℕ} (p : Fin n → S) :
    ((i : Fin n) → kernel ρ (p i)) →ₛₗ[τ] ((i : Fin n) → kernel σ (p i)) where
  toFun ξ i := kernelTransport ρ σ f hf (p i) (ξ i)
  map_add' ξ η := by
    funext i
    exact map_add (kernelTransport ρ σ f hf (p i)) _ _
  map_smul' a ξ := by
    funext i
    exact (kernelTransport ρ σ f hf (p i)).map_smul' _ _

/-- **Finite primary transport reads the original semilinear value.** For
representations $\rho,\sigma$, an intertwiner $f$ and finite primary components
$x_i$, the value in $N$ of the transported $i$th component is $f(x_i)$.

Source: derived here.
-/
@[simp] theorem finiteKernelProductTransport_val {n : ℕ} (p : Fin n → S)
    (ξ : (i : Fin n) → kernel ρ (p i)) (i : Fin n) :
    (finiteKernelProductTransport ρ σ f hf p ξ i : N) = f (ξ i) := rfl

/-- **Original finite primary addition commutes with semilinear transport.**
For representations $\rho,\sigma$ and an intertwiner $f$, transporting the
sum of primary components is the sum of their original transported values.
This equality does not need coprimality of the finite labels.

Source: derived here.
-/
theorem finiteKernelJoin_naturality {n : ℕ} (p : Fin n → S) :
    (kernelTransport ρ σ f hf (∏ i, p i)).comp (finiteKernelJoin ρ p) =
      (finiteKernelJoin σ p).comp (finiteKernelProductTransport ρ σ f hf p) := by
  apply LinearMap.ext
  intro ξ
  apply Subtype.ext
  change f (∑ i, (ξ i : M)) = ∑ i, f (ξ i : M)
  exact map_sum f _ _

/-- **Canonical finite primary projections commute with semilinear transport.**
For representations $\rho,\sigma$, an intertwiner $f$ and pairwise-coprime
labels $p_i$, projection after transporting an original product-kernel element
equals componentwise transport after projection.

Source: derived here.
-/
theorem finiteKernelEquiv_naturality {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ξ : kernel ρ (∏ i, p i)) :
    finiteKernelEquiv σ p h (kernelTransport ρ σ f hf (∏ i, p i) ξ) =
      finiteKernelProductTransport ρ σ f hf p (finiteKernelEquiv ρ p h ξ) := by
  apply finiteKernelJoin_injective σ p h
  rw [finiteKernelJoin_equiv]
  have hh := DFunLike.congr_fun (finiteKernelJoin_naturality ρ σ f hf p)
    (finiteKernelEquiv ρ p h ξ)
  simpa only [LinearMap.comp_apply, finiteKernelJoin_equiv] using hh

/-- **Inverse finite primary decomposition commutes with semilinear transport.**
For representations $\rho,\sigma$, an intertwiner $f$ and pairwise-coprime
labels, transporting the inverse decomposition of original components equals
inverse decomposition of the transported components.

Source: derived here.
-/
theorem finiteKernelEquiv_symm_naturality {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ξ : (i : Fin n) → kernel ρ (p i)) :
    kernelTransport ρ σ f hf (∏ i, p i) ((finiteKernelEquiv ρ p h).symm ξ) =
      (finiteKernelEquiv σ p h).symm (finiteKernelProductTransport ρ σ f hf p ξ) := by
  simpa only [finiteKernelEquiv_symm_apply, LinearMap.comp_apply] using
    DFunLike.congr_fun (finiteKernelJoin_naturality ρ σ f hf p) ξ

/-- **Actual semilinear transport of finite quotient readings.** For
representations $\rho,\sigma$ and an intertwining semilinear map $f$, send each
original class $[x_i]_{p_i}$ to $[f(x_i)]_{p_i}$ in the target quotient.

Source: derived here.
-/
def finiteQuotientProductTransport {n : ℕ} (p : Fin n → S) :
    ((i : Fin n) → quotient ρ (p i)) →ₛₗ[τ] ((i : Fin n) → quotient σ (p i)) where
  toFun ξ i := quotientTransport ρ σ f hf (p i) (ξ i)
  map_add' ξ η := by
    funext i
    exact map_add (quotientTransport ρ σ f hf (p i)) _ _
  map_smul' a ξ := by
    funext i
    exact (quotientTransport ρ σ f hf (p i)).map_smul' _ _

/-- **Finite Chinese remainder readings commute with semilinear transport.**
For representations $\rho,\sigma$ and an intertwiner $f$, the two maps from
the original product-image quotient to the finite target quotient family
agree. Every component reads $[f(x)]_{p_i}$ from the original class $[x]$.
No coprimality is required for this equality.

Source: derived here.
-/
theorem finiteQuotientMap_naturality {n : ℕ} (p : Fin n → S) :
    (finiteQuotientMap σ p).comp (quotientTransport ρ σ f hf (∏ i, p i)) =
      (finiteQuotientProductTransport ρ σ f hf p).comp (finiteQuotientMap ρ p) := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨x, rfl⟩ := (image ρ (∏ i, p i)).mkQ_surjective ξ
  rfl

/-- **Canonical finite Chinese remainder equivalences are semilinearly natural.**
For representations $\rho,\sigma$, an intertwiner $f$ and pairwise-coprime
labels, applying the canonical finite quotient equivalence after transport
equals transporting every original quotient reading after decomposition.

Source: derived here.
-/
theorem finiteQuotientEquiv_naturality {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j))) (ξ : quotient ρ (∏ i, p i)) :
    finiteQuotientEquiv σ p h (quotientTransport ρ σ f hf (∏ i, p i) ξ) =
      finiteQuotientProductTransport ρ σ f hf p (finiteQuotientEquiv ρ p h ξ) := by
  simpa only [LinearMap.comp_apply, finiteQuotientEquiv_apply] using
    DFunLike.congr_fun (finiteQuotientMap_naturality ρ σ f hf p) ξ

/-- **Inverse finite Chinese remainder joining is semilinearly natural.**
For representations $\rho,\sigma$, an intertwiner $f$ and pairwise-coprime
labels, transporting the original joined quotient class equals joining the
transported finite readings by the canonical inverse in the target module.

Source: derived here.
-/
theorem finiteQuotientEquiv_symm_naturality {n : ℕ} (p : Fin n → S)
    (h : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (ξ : (i : Fin n) → quotient ρ (p i)) :
    quotientTransport ρ σ f hf (∏ i, p i) ((finiteQuotientEquiv ρ p h).symm ξ) =
      (finiteQuotientEquiv σ p h).symm (finiteQuotientProductTransport ρ σ f hf p ξ) := by
  apply (finiteQuotientEquiv σ p h).injective
  rw [finiteQuotientEquiv_naturality, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end LinearMap.CoprimeOperators
