# Triangulated structure on the stable homotopy category

The homotopy category $h\mathrm{Sp}$ of spectra is a triangulated category whose shift automorphism is suspension $\Sigma$ and whose distinguished triangles are the diagrams isomorphic to cofiber (= fiber) sequences $X \xrightarrow{f} Y \to \operatorname{cofib}(f) \to \Sigma X$.

Let $h\mathrm{Sp}$ be the homotopy category of $\mathrm{Sp}$, with morphism sets $[X, Y] = \pi_0 \operatorname{Map}_{\mathrm{Sp}}(X, Y)$.

1. The category $h\mathrm{Sp}$ is additive: finite coproducts (wedges) and finite products agree, and every morphism set $[X, Y]$ carries a canonical abelian group structure compatible with composition.
2. Suspension $\Sigma \colon h\mathrm{Sp} \to h\mathrm{Sp}$ is an additive autoequivalence with inverse $\Omega = \Sigma^{-1}$.
3. Defining a triangle

$$
X \xrightarrow{\;f\;} Y \xrightarrow{\;g\;} Z \xrightarrow{\;h\;} \Sigma X
$$

in $h\mathrm{Sp}$ to be **distinguished** when it is isomorphic in $h\mathrm{Sp}$ to the image of a cofiber (equivalently fiber) sequence $X \to Y \to \operatorname{cofib}(f) \to \Sigma X$ in $\mathrm{Sp}$ endows $(h\mathrm{Sp}, \Sigma)$ with the structure of a triangulated category satisfying all four Verdier axioms (TR1–TR4, including the octahedral axiom).
4. For every spectrum $W$ and every distinguished triangle $X \to Y \to Z \to \Sigma X$, the induced Puppe sequences in $[W, -]_*$ and $[-, W]^*$ are long exact sequences of abelian groups; in particular, taking $W = \mathbb{S}$ gives the long exact sequence of stable homotopy groups

$$
\cdots \longrightarrow \pi_k(X) \longrightarrow \pi_k(Y) \longrightarrow \pi_k(Z) \longrightarrow \pi_{k-1}(X) \longrightarrow \cdots.
$$

## Expansion

Break the proof into: (1) additivity of $h\mathrm{Sp}$ from stability ($\Sigma \dashv \Omega$ equivalence and biproducts); (2) construction of the connecting boundary map $\operatorname{cofib}(f) \to \Sigma X$ via the iterated pushout pasting lemma and verification of the rotation sign $-\Sigma f$; (3) verification of axioms TR1–TR3 and the octahedral axiom TR4 from pasting of pushout/pullback diagrams in $\mathrm{Sp}$; and (4) cohomological/homological exactness of the represented functors $[W, -]$ and $[-, W]$.

## Depends on

- [The category of spectra](../spectra.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Proof depends on

- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)
- [Stable exactness and long exact sequences](../../../../homotopical-algebra/model-category-development/stable-exactness.md)

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Section 1.1.2, Theorem 1.1.2.14.
- M. Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), Mathematical Surveys and Monographs **63**, American Mathematical Society, 1999, Chapter 7, Theorem 7.1.6 and Theorem 7.1.11.
- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://press.uchicago.edu/ucp/books/book/chicago/S/bo21302708.html), University of Chicago Press, 1974, Part III, Section 3.
