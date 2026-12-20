# A natural-quantifier normal form for the third real halting problem

Let $\mathbb H$ be the BSS halting problem for constant-free program codes, and
let $\mathbb H^{\mathbb H^{\mathbb H}}$ be the halting problem for constant-free
BSS machines with oracle $\mathbb H^{\mathbb H}$. A set $S\subseteq\mathbb R^*$
is BSS many-one reducible to $\mathbb H^{\mathbb H^{\mathbb H}}$ if and only if
there is a BSS-decidable predicate $W$ such that

$$
\vec x\in S \quad\Longleftrightarrow\quad
\exists u\in\mathbb N\;\forall v\in\mathbb N\;\exists w\in\mathbb N:
W(\vec x,u,v,w).
$$

The predicate is decided without a halting oracle on the encoded tuple of the
finite real input and the three natural numbers. All three quantifiers range
over naturals, not over reals. A many-one reduction here is a total
BSS-computable map whose inverse image of the target set is $S$.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)

## Sources

- T. Gärtner and M. Ziegler, “Real analytic machines and degrees: a topological view on algebraic limiting computation”, *Logical Methods in Computer Science* 7(3):11 (2011), [arXiv:1006.0398v3](https://arxiv.org/abs/1006.0398v3): §3.3, proof of Theorem 3.11(c), Eq. (3.2), p. 18. They state this equivalence explicitly and attribute it to F. Cucker, “The arithmetical hierarchy over the reals”, *Journal of Logic and Computation* 2(3), 375–395 (1992), Theorem 2.11.
