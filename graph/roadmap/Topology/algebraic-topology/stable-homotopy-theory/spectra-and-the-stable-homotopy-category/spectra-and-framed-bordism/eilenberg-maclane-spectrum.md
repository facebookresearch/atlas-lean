# Eilenberg–MacLane spectra

For an abelian group $A$, the Eilenberg–MacLane spectrum $HA \in \mathrm{Sp}$ is the unique spectrum (up to canonical equivalence) with $\pi_0(HA) \cong A$ and $\pi_k(HA) = 0$ for all $k \neq 0$, represented by the sequential $\Omega$-spectrum whose $n$-th space is $K(A, n)$ and representing ordinary singular homology and cohomology with coefficients in $A$.

Let $A$ be an abelian group. Choose CW Eilenberg–MacLane spaces $K(A, n)$ for $n \ge 0$ (with $K(A, 0) = A$ discrete) together with weak homotopy equivalences $\tilde{\sigma}_n \colon K(A, n) \xrightarrow{\sim} \Omega K(A, n + 1)$ inducing the identity on $\pi_n$. Their adjoints $\sigma_n \colon S^1 \wedge K(A, n) \to K(A, n + 1)$ define a sequential $\Omega$-spectrum $HA$, the **Eilenberg–MacLane spectrum** of $A$. Passing to $\mathrm{Sp}$ via the model comparison:

1. Its homotopy groups satisfy $\pi_0(HA) \cong A$ and $\pi_k(HA) = 0$ for every integer $k \neq 0$.
2. For every pointed CW complex $X$ and integer $q \in \mathbb{Z}$, the generalized cohomology and homology theories represented by $HA$ agree naturally with ordinary reduced singular cohomology and homology:

$$
(HA)^q(X) \cong \widetilde{H}^q(X; A), \qquad (HA)_q(X) \cong \widetilde{H}_q(X; A).
$$

3. When $R$ is an associative (respectively commutative) ring, the cup-product maps $K(R, m) \wedge K(R, n) \to K(R, m + n)$ endow $HR$ with the structure of an associative (respectively commutative) homotopy ring spectrum in $h\mathrm{Sp}$. On the point-set level, the symmetric spectrum of pointed simplicial sets $n \mapsto \widetilde{R}[S^n]$ (Hovey–Shipley–Smith, Example 1.2.5) realizes $HR$ as a strict associative (respectively commutative) ring spectrum, and $n \mapsto \widetilde{M}[S^n]$ realizes $HM$ as a strict $HR$-module spectrum for any $R$-module $M$.

## Depends on

- [Sequential spectra of based spaces](../sequential-spectra.md)
- [The category of spectra](../spectra.md)
- [Eilenberg–MacLane space](../../../homotopy-theory/is-eilenberg-maclane-space.md)
- [The reduced cohomology theory of a spectrum](../../generalized-homology-and-cohomology-theories/spectrum-cohomology.md)
- [Generalized homology represented by a spectrum](../../generalized-homology-and-cohomology-theories/generalized-homology.md)

## Proof depends on

- [Sequential and symmetric models of spectra](../sequential-spectrum-comparison.md)
- [Cohomology representability by Eilenberg–MacLane spaces](../../unstable-to-stable-and-serre-finiteness/cohomology-representability-eilenberg-maclane.md)
- [Ring spectra](../../ring-spectra.md)

## Sources

- R. M. Switzer, [*Algebraic Topology — Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6), Grundlehren der mathematischen Wissenschaften **212**, Springer, 1975, Chapter 8, Example 8.21, and Chapter 13.
- M. Hovey, B. Shipley, and J. Smith, [“Symmetric spectra”](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), 149–208, Example 1.2.5.
