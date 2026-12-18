# Semisimplified reduction modulo λ of an integral λ-adic representation

Let $E$ be a finite extension of $\mathbb{Q}_\ell$ with valuation ring $\mathcal{O}_E$, maximal ideal $\mathfrak{m}_E$ and
residue field $k_E$, let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ and let
$\rho \colon G \to \mathrm{GL}_n(\mathcal{O}_E)$ be a continuous homomorphism. Let
$\tilde\rho \colon G \to \mathrm{GL}_n(k_E)$ be its reduction modulo $\mathfrak{m}_E$, and $\varphi$ the semisimplification
of $\tilde\rho$: the direct sum of the composition factors of the $k_E[G]$-module $k_E^n$, which is well defined up to
isomorphism by the Jordan–Hölder theorem. Then $\varphi$ is a semisimple linear representation of $G$ over the finite
field $k_E$, continuous for the discrete topology, so that $\varphi(G)$ is finite, and for every $s \in G$

$$\det(1 - \varphi(s) T) = \det(1 - \tilde\rho(s) T) \in k_E[T]$$

is the reduction modulo $\mathfrak{m}_E$ of $\det(1 - \rho(s) T) \in \mathcal{O}_E[T]$. If $\rho$ is unramified at a prime
$p$, so are $\tilde\rho$ and $\varphi$, and $P_{\varphi,p}(T)$ is the reduction of $P_{\rho,p}(T)$, with the notation of
[Semisimple Galois representations with the same Frobenius polynomials](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md).

For any group and any commutative local ring,
[the semisimplified reduction of an integral representation](../../../../../RepresentationTheory/representations-of-groups/semisimple-representations/exists-is-semisimple-representation-char.md)
gives a semisimple representation of the same dimension whose characteristic polynomials are the reductions of those
of $\rho$; the statement above adds that $\varphi$ is the direct sum of the composition factors, that $\varphi$ is
continuous with finite image, and the behaviour at unramified primes.

This is the step of §6.12 of Deligne–Serre from $\rho_\lambda$ to $\varphi$. The
[semisimplification with the same characteristic polynomials](../../../../../RepresentationTheory/representations-of-groups/exists-semisimple-charpoly-eq.md)
gives a semisimple representation of the same dimension with the same characteristic polynomials. Here $\varphi$ is the direct sum of the composition factors as above; the characteristic polynomial of a reduced matrix is the reduction of its characteristic polynomial.
The kernel of
$\mathrm{GL}_n(\mathcal{O}_E) \to \mathrm{GL}_n(k_E)$ is open, so $\tilde\rho$ is continuous with finite image, and so is
$\varphi$, on which $G$ acts through the same finite quotient. The characteristic polynomial of $\tilde\rho(s)$ is the
reduction of that of $\rho(s)$, and in a basis adapted to a composition series $\tilde\rho(s)$ is block upper triangular
with the matrices of $\varphi(s)$ on the diagonal, so the two have the same characteristic polynomial. An element of an
inertia group that acts trivially through $\rho$ acts trivially on $k_E^n$ and so on every composition factor.

## Depends on

- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations, Frobenius elements and $P_{\rho,p}$

## Proof depends on

- [Semisimplification with the same characteristic polynomials](../../../../../RepresentationTheory/representations-of-groups/exists-semisimple-charpoly-eq.md), for the existence of a semisimple representation of the same dimension with the same characteristic polynomials

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.12, p. 523 ("Par réduction mod λ on déduit de
  $\rho_\lambda$ une représentation $\tilde\rho_\lambda : G \to \mathbf{GL}_2(k_\lambda)$. Soit φ la semi-simplifiée de
  $\tilde\rho_\lambda$; c'est une représentation semi-simple, non ramifiée en dehors de Nl, et qui satisfait à (6.7.1).
  Le groupe φ(G) est fini"); §3.1 and (3.1.1), pp. 512–513, for linear representations over a finite field and the
  polynomials $P_{\rho,p}$.