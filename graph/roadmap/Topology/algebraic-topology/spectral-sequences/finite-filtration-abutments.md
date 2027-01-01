# Abutment filtrations for a finite CW filtration

Let $\varnothing=X_{-1}\subseteq X_0\subseteq\cdots\subseteq X_N=X$
be a finite filtration of a CW complex by subcomplexes, with $N\geq 0$.
Extend the filtration by $\varnothing$ below $-1$ and by $X$ above $N$.
Let $T$ be a spectrum, and use unreduced groups on spaces and reduced
groups of pointed cofibers on pairs. Form the exact couples from the long
exact sequences of consecutive pairs, with first pages

$$
E^1_{s,t}=T_{s+t}(X_s,X_{s-1}),\qquad
E_1^{s,t}=T^{s+t}(X_s,X_{s-1})
\quad (s,t\in\mathbb Z).
$$

For each $n\in\mathbb Z$ the inclusions give the filtrations

$$
F_s T_n(X)=\operatorname{im}\bigl(T_n(X_s)\to T_n(X)\bigr),\qquad
F^s T^n(X)=\ker\bigl(T^n(X)\to T^n(X_{s-1})\bigr).
$$

The first increases from $F_{-1}=0$ to $F_N=T_n(X)$, and the second
decreases from $F^0=T^n(X)$ to $F^{N+1}=0$. Both spectral sequences
stabilize by page $N+1$, with no bound on the degrees of the coefficients.
For $0\leq s\leq N$ their limiting terms are

$$
E^\infty_{s,n-s}\cong F_s T_n(X)/F_{s-1}T_n(X),\qquad
E_\infty^{s,n-s}\cong F^s T^n(X)/F^{s+1}T^n(X).
$$

## Depends on

- [CW pairs](../homotopy-theory/cw-subcomplex.md)
- [Quotients by based subcomplexes](../../not-yet-classified/based-cwcomplex/quotient.md)
- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology.md)
- [Cohomology represented by a spectrum](../stable-homotopy-theory/spectrum-cohomology.md)
- [Exactness of the homology sequence of a pair](../../not-yet-classified/eilenberg-steenrod/is-exact.md)
- [The cohomology connecting map](../../not-yet-classified/eilenberg-steenrod/coboundary.md)
- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md): the pointed quotients model the cofibers of the inclusions.
- [Generalized homology of the empty space](../../not-yet-classified/pair-sequence-exact/is-zero-absolute-pempty-2.md)
- [Reduced generalized cohomology theories](../stable-homotopy-theory/generalized-cohomology.md): the one-point based space has zero reduced groups.
- [First isomorphism theorem for groups](../../../GroupTheory/group-basics/first-isomorphism-groups.md)

## Expansion

Identify the images of iterated inclusion and restriction in the derived
couples. Separate the terminal cokernel calculation in homology from the
terminal kernel calculation in cohomology.

## Sources

- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, author's online edition, A.3.1(b), Definition A.3.3 and Theorem A.3.7, for the pair sequences and skeletal indexing.
- Haynes Miller, [*Lectures on Algebraic Topology II*](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch4/), MIT 18.906, Spring 2020, §25, pp. 83–86, for the derived couple convention, and §29, p. 100, for cohomological indexing. The stabilization bound and both filtration formulas for finite filtrations are derived here.
