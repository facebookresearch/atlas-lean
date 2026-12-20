# The Adams–Novikov spectral sequence

The $BP$-based Adams resolution of a spectrum builds an Adams tower using the unit of $BP$. The flat Hopf algebroid $(BP_*,BP_*BP)$ describes its algebraic input. For a bounded-below $p$-local spectrum $X$, the usual $BP$-based spectral sequence takes the form

$$E_2^{s,t}=\operatorname{Ext}^{s,t}_{BP_*BP}(BP_*,BP_*X)\Longrightarrow\pi_{t-s}X.$$

The Ext groups are comodule Ext; their cobar complex is assembled from
iterated tensor products of cooperations with $BP_*X$. Its differential
uses the unit, coproduct and coaction. Here $s$ is the cobar degree and
$t$ the internal degree. An Adams tower in general computes the homotopy of its totalization. Here the fibre of $S_{(p)}\to BP$ has vanishing homotopy in degrees $\le0$. Its successive smash powers therefore become arbitrarily connective when smashed with a bounded-below $X$, giving convergence to $X$. The target is $p$-local, not implicitly $p$-complete.

The comodule records strict $p$-typical coordinate changes, so calculations can be organized by invariant height ideals. This is the link between formal groups and stable stems: the $E_2$-page is algebraic, while differentials and extension problems still have to be resolved to find homotopy groups.

## Depends on

- [Stable homotopy groups](../stable-homotopy-theory/stable-homotopy-groups.md)
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)
- [The Brown–Peterson spectrum](../complex-oriented-cohomology/brown-peterson-spectrum.md)
- [Brown–Peterson cooperations](../complex-oriented-cohomology/bp-cooperations.md)
- [$E_*$-Adams resolution](chromatic-descent-and-telescopes/e-star-adams-resolution.md)
- [Cobar resolution and complex](../complex-oriented-cohomology/cobar-complex-comodule.md)

## Proof depends on

- [The Brown–Peterson spectrum](../complex-oriented-cohomology/brown-peterson-spectrum.md)
- [Brown–Peterson cooperations](../complex-oriented-cohomology/bp-cooperations.md), for flatness and identification of the cobar terms.
- [The $E_2$-term of the Adams spectral sequence](chromatic-descent-and-telescopes/adams-spectral-sequence-e2-term.md)
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md), for passage from the tower to its abutment.

## Expansion

- Prove that if $E$ is a commutative associative connective ring spectrum for which $\pi_0(E) \otimes \pi_0(E) \to \pi_0(E)$ is an isomorphism, $E_*(E)$ is flat over $\pi_*(E)$, and $H_r(E; R)$ is finitely generated over $R$ for every $r$, where $R \subset \mathbb{Q}$ is the largest subring to which $\mathbb{Z} \to \pi_0(E)$ extends, then for every spectrum $X$, setting $X_0 = X$, $K_s = E \wedge X_s$ and $X_{s+1}$ the fiber of $X_s \to K_s$ for all $s \ge 0$ gives an $E_*$-Adams resolution of $X$ (Ravenel, Section 2.2, Lemma 2.2.9).
- Prove that if $X$ is connective and $E$ is a commutative associative connective ring spectrum for which $\pi_0(E) \otimes \pi_0(E) \to \pi_0(E)$ is an isomorphism, $E_*(E)$ is flat over $\pi_*(E)$, and $H_r(E; R)$ is finitely generated over $R$ for every $r$, where $R \subset \mathbb{Q}$ is the largest subring to which $\mathbb{Z} \to \pi_0(E)$ extends, then $X$ has an $E$-completion $X \to X_b$, an $E_*$-homology isomorphism to a spectrum with an $E_*$-Adams resolution whose inverse limit is a point, with $X_b = X_{(p)}$ when $\pi_0(E) = \mathbb{Z}_{(p)}$ (used without proof in Ravenel, Section 2.2, Theorem 2.2.13, citing Adams, Theorem 14.6 and §15).
- Prove that $BP$ is a commutative associative connective ring spectrum for which $\pi_0(BP) \otimes \pi_0(BP) \to \pi_0(BP)$ is an isomorphism, $BP_*(BP)$ is flat over $\pi_*(BP)$, and $H_r(BP; \mathbb{Z}_{(p)})$ is finitely generated over $\mathbb{Z}_{(p)}$ for every $r$ (Ravenel, Section 2.2, Proposition 2.2.6).

## Sources

- Douglas C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://doi.org/10.1090/chel/347), 2nd ed., §2.2, Theorem 4.4.1, and Appendix 1, §2 (the cobar complex A1.2.11).
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Appendix A, §6, for the construction and convergence of Adams spectral sequences.
- Paul G. Goerss, [*The Adams–Novikov Spectral Sequence and the Homotopy Groups of Spheres*](https://arxiv.org/abs/0802.1006), lecture survey for the comodule description and chromatic methods.
- Jacob Lurie, [*The Adams Spectral Sequence for MU*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture9.pdf), Lecture 9, for the tower and Hopf algebroid description.
