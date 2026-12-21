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

- The identification $F(\Sigma^n\mathbb S,Y)\simeq\Sigma^{-n}Y$ for all $n\in\mathbb Z$ and spectra $Y$, compatible with assembly.
- The fiber sequence $F(C,Y)\to F(B,Y)\to F(A,Y)$ for any cofiber sequence $A\to B\to C$ and spectrum $Y$.
- Closure of the spectra with invertible assembly for every $Y$ under shifts, finite wedges, retracts and two-out-of-three in cofiber sequences.
- Closure of finite spectra under fibers of maps between finite spectra.
- The grading comparison $\pi_k F(X,E)\cong[\Sigma^k X,E]\cong[X,\Sigma^{-k}E]=E^{-k}(X)$ for spectra $X,E$ and $k\in\mathbb Z$.
- The Alexander duality realization $D(\Sigma^\infty K)\simeq\Sigma^{1-N}\Sigma^\infty(S^N\setminus K)$ for a nonempty proper finite subcomplex $K\subset S^N$, with reduced suspension spectra on both sides.

## Depends on

- [Finite spectra](../finite-spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [The category of spectra](../spectra.md): the notation $[W,Y]$ for morphisms in $h\mathrm{Sp}$.
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md): the grading $\pi_k$.
- [Exact pairings of objects](../../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/exact-pairings-of-objects/statement.md): the triangle identities for evaluation $DX\wedge X\to\mathbb S$ and coevaluation $\mathbb S\to X\wedge DX$.
- [Generalized homology represented by a spectrum](../generalized-homology.md)
- [The reduced cohomology theory of a spectrum](../spectrum-cohomology.md)

## Proof depends on

- [Finite spectra](../finite-spectra.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Triangulated structure on the stable homotopy category](triangulated-structure-stable-homotopy-category.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md): the fiber and cofiber sequences and inverse shifts.
- [The five lemma in an abelian category](../../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/the-five-lemma-in-an-abelian-category/statement.md): the isomorphism criterion for maps of exact sequences of represented groups.
- [The assembly criterion for dualizability](assembly-criterion-for-dualizability.md): the exact pairing and biduality isomorphism in $h\mathrm{Sp}$, with $Y\wedge DX$ identified with $DX\wedge Y$ by symmetry.

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://press.uchicago.edu/ucp/books/book/chicago/S/bo21302708.html), University of Chicago Press, 1974, Part III, Section 5.
- R. M. Switzer, [*Algebraic Topology — Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6), Grundlehren der mathematischen Wissenschaften **212**, Springer, 1975, Chapter 14, Theorems 14.30–14.37.
