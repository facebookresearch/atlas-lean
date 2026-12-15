# Larsen–Pink dimensional non-concentration inequality for symmetric subsets

For an algebraic group $\mathbf{G}$ of bounded complexity $M$ and positive dimension over an algebraically closed field and a symmetric subset $A \subseteq \mathbf{G}$, either $\mathbf{G}$ has a bounded-complexity normal subgroup, $A$ lies in a proper subvariety, or $|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}$.

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$ and positive dimension $\dim \mathbf{G} \ge 1$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A = A^{-1}$). Then at least one of the following three alternatives holds:

1. $\mathbf{G}$ contains a proper normal algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension;
2. $A$ is contained in a proper Zariski-closed subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$; or
3. There exists a constant $C = O_M(1)$ (depending only on $M$) such that for every Zariski-closed subvariety $V \subseteq \mathbf{G}$ of complexity at most $M$,

$$|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}.$$

When $A$ is a sufficiently Zariski-dense $K$-approximate subgroup of an almost simple algebraic group $\mathbf{G}$, $|A^C| \le K^{C - 1} |A|$, giving the non-concentration bound $|A \cap V| \le C K^{O_M(1)} |A|^{\dim V / \dim \mathbf{G}}$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [Escape from proper algebraic subvarieties in algebraic groups](escape-from-subvarieties-lemma.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)
- [Product-conjugation phenomenon for varieties](product-conjugation-phenomenon-for-varieties.md)
- [Larsen–Pink inductive step for symmetric subsets](larsen-pink-inductive-step.md)

## Expansion

- Define varieties of complexity at most $M$: sets $V\setminus W\subseteq\mathbb P^n(k)$ where $V$ and $W$ are projective varieties of complexity at most $M$, that is, common zero sets in $\mathbb P^n(k)$ of $m$ homogeneous polynomials of degree at most $M$ with $0\le n,m\le M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define constructible sets of complexity at most $M$: Boolean combinations of at most $M$ projective varieties of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define regular maps of complexity at most $M$: for varieties $V\subseteq\mathbb P^n(k)$ and $W\subseteq\mathbb P^m(k)$ of complexity at most $M$, maps $f:V\to W$ such that $V$ is covered by at most $M$ varieties $V_j$ of complexity at most $M$, each $f(V_j)$ lies in a standard affine chart of $\mathbb P^m(k)$, and on $V_j$ the map $f$ is $(P_{j,1}/Q_{j,1},\ldots,P_{j,m}/Q_{j,m})$ with homogeneous polynomials $P_{j,l},Q_{j,l}$ of equal degree at most $M$ and $Q_{j,l}$ nonvanishing on $V_j$ (Breuillard, Green and Tao, 2011, Section 3, definition of regular maps).
- Define algebraic groups of complexity at most $M$: varieties of complexity at most $M$ that are groups whose multiplication and inversion are regular maps of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of algebraic groups).
- Prove that a $0$-dimensional constructible set of complexity at most $M$ is finite of cardinality $O_M(1)$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Weak Bezout]).

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Theorem 4.1, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
- M. J. Larsen and R. Pink, *Finite subgroups of algebraic groups*, J. Amer. Math. Soc. 24(4) (2011), 1105–1158, Theorem 4.2, [DOI: 10.1090/s0894-0347-2011-00695-4](https://doi.org/10.1090/s0894-0347-2011-00695-4).
- L. Pyber and E. Szabó, *Growth in finite simple groups of Lie type*, J. Amer. Math. Soc. 29(1) (2016), 95–146, Theorem 40, [DOI: 10.1090/s0894-0347-2014-00821-3](https://doi.org/10.1090/s0894-0347-2014-00821-3).
