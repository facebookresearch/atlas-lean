# Spanier–Whitehead duality for finite spectra

Every finite spectrum $X$ is dualizable in the symmetric monoidal category $(\mathrm{Sp}, \wedge, \mathbb{S})$: its Spanier–Whitehead dual $DX = F(X, \mathbb{S})$ is finite, the canonical map $DX \wedge Y \to F(X, Y)$ and biduality map $X \to D(DX)$ are equivalences, and for every spectrum $E$ and integer $k$, $E_k(DX) \cong E^{-k}(X)$.

Let $F(-, -)$ denote the internal function spectrum right adjoint to the smash product $\wedge$ on $\mathrm{Sp}$, so that $[W \wedge X, Y] \cong [W, F(X, Y)]$ naturally for all spectra $W, X, Y$. Define the **Spanier–Whitehead dual** of $X$ by $DX = F(X, \mathbb{S})$. If $X$ is a finite spectrum (a retract in $h\mathrm{Sp}$ of a finite cell spectrum), then:

1. $DX$ is again a finite spectrum, with $D(\Sigma^n \mathbb{S}) \simeq \Sigma^{-n} \mathbb{S}$ for every $n \in \mathbb{Z}$.
2. For every spectrum $Y$, the canonical assembly map

$$
DX \wedge Y \xrightarrow{\;\sim\;} F(X, Y)
$$

is an equivalence in $\mathrm{Sp}$, and the evaluation-coevaluation duality data make $X$ strongly dualizable in $(h\mathrm{Sp}, \wedge, \mathbb{S})$.
3. The canonical biduality map $X \xrightarrow{\sim} D(DX)$ is an equivalence, and for every spectrum $E$ and every $k \in \mathbb{Z}$,

$$
E_k(DX) \cong \pi_k(E \wedge DX) \cong \pi_k F(X, E) \cong E^{-k}(X).
$$

## Expansion

Break the proof into: (1) verification of the claims on spheres $X = \Sigma^n \mathbb{S}$; (2) stability of the full subcategory of strongly dualizable spectra under shifts, cofiber sequences (using the five lemma on represented homotopy groups), finite wedges, and retracts; (3) verification of biduality $X \xrightarrow{\sim} D(DX)$ and the homology–cohomology duality isomorphism $E_k(DX) \cong E^{-k}(X)$ by thick-subcategory induction from sphere cells; and (4) the classical Alexander duality realization $D(\Sigma^\infty K) \simeq \Sigma^{1-N} \Sigma^\infty(S^N \setminus K)$ (reduced suspension spectra) for a nonempty proper finite subcomplex $K \subset S^N$.

## Depends on

- [Finite spectra](../finite-spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Generalized homology represented by a spectrum](../../generalized-homology-and-cohomology-theories/generalized-homology.md)
- [The reduced cohomology theory of a spectrum](../../generalized-homology-and-cohomology-theories/spectrum-cohomology.md)

## Proof depends on

- [Finite spectra](../finite-spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Triangulated structure on the stable homotopy category](triangulated-structure-stable-homotopy-category.md)

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://press.uchicago.edu/ucp/books/book/chicago/S/bo21302708.html), University of Chicago Press, 1974, Part III, Section 5.
- R. M. Switzer, [*Algebraic Topology — Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6), Grundlehren der mathematischen Wissenschaften **212**, Springer, 1975, Chapter 14, Theorems 14.30–14.37.
