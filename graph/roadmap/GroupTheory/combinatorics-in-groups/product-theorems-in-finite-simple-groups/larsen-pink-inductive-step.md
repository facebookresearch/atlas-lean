# Larsen–Pink inductive step for symmetric subsets

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A=A^{-1}$). Let $V^-,V^+ \subseteq \mathbf{G}$ be subvarieties of complexity at most $M$, and write $d^-=\dim V^-$ and $d^+=\dim V^+$. Suppose that

$$
0 < d^- \le d^+ < \dim \mathbf{G}.
$$

Then at least one of the following three alternatives holds:

1. $\mathbf{G}$ contains a proper [normal](../../group-basics/normal-subgroup.md) algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension.
2. $A$ is contained in a subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$.
3. There exist subvarieties $\widetilde V^-,\widetilde V^+ \subseteq \mathbf{G}$ of complexity $O_M(1)$ such that

$$
|A \cap V^-|\,|A \cap V^+|
\le 4|A^4 \cap \widetilde V^-|\,|A^4 \cap \widetilde V^+|,
$$

and, writing $\widetilde d^-=\dim \widetilde V^-$ and $\widetilde d^+=\dim \widetilde V^+$, either

$$
\widetilde d^- < d^-,
\qquad
\widetilde d^+ > d^+,
\qquad
\widetilde d^-+\widetilde d^+=d^-+d^+,
$$

or

$$
\widetilde d^-+\widetilde d^+<d^-+d^+.
$$

Here $A^4$ is the set of products $a_1a_2a_3a_4$ with $a_1,a_2,a_3,a_4\in A$, and $O_M(1)$ denotes a bound depending only on $M$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [Product-conjugation phenomenon for varieties](product-conjugation-phenomenon-for-varieties.md)

## Expansion

- Define varieties of complexity at most $M$: sets $V\setminus W\subseteq\mathbb P^n(k)$ where $V$ and $W$ are projective varieties of complexity at most $M$, that is, common zero sets in $\mathbb P^n(k)$ of $m$ homogeneous polynomials of degree at most $M$ with $0\le n,m\le M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define constructible sets of complexity at most $M$: Boolean combinations of at most $M$ projective varieties of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define regular maps of complexity at most $M$: for varieties $V\subseteq\mathbb P^n(k)$ and $W\subseteq\mathbb P^m(k)$ of complexity at most $M$, maps $f:V\to W$ such that $V$ is covered by at most $M$ varieties $V_j$ of complexity at most $M$, each $f(V_j)$ lies in a standard affine chart of $\mathbb P^m(k)$, and on $V_j$ the map $f$ is $(P_{j,1}/Q_{j,1},\ldots,P_{j,m}/Q_{j,m})$ with homogeneous polynomials $P_{j,l},Q_{j,l}$ of equal degree at most $M$ and $Q_{j,l}$ nonvanishing on $V_j$ (Breuillard, Green and Tao, 2011, Section 3, definition of regular maps).
- Define algebraic groups of complexity at most $M$: varieties of complexity at most $M$ that are groups whose multiplication and inversion are regular maps of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of algebraic groups).
- Define $O_M(1)$-generic points and $O_M(1)$-Zariski open sets: a property holds for $O_M(1)$-generic points of a variety $X$ of complexity at most $M$ if it holds at every point of $X\setminus U$ for some subvariety $U\subseteq X$ of complexity $O_M(1)$ with $\dim U<\dim X$, and such a set $X\setminus U$ is $O_M(1)$-Zariski open (Breuillard, Green and Tao, 2011, Section 3, definition of generic points).
- Define an essential product of subvarieties $V,W\subseteq\mathbf G$ of complexity at most $M$: a subvariety $R\subseteq\mathbf G$ with $\dim R\le\dim V+\dim W$ for which some $O_M(1)$-Zariski open subset $X'\subseteq V\times W$ satisfies $vw\in R$ for every $(v,w)\in X'$ and, for every $r\in R$, the set $\{(v,w)\in X':vw=r\}$ is constructible of complexity $O_M(1)$ and dimension at most $\dim V+\dim W-\dim R$ (Breuillard, Green and Tao, 2011, Section 3, the lemma on generic mapping and generic fibres and the paragraph defining essential products).
- Prove that the composition of two regular maps of complexity at most $M$ is a regular map of complexity $O_M(1)$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Composition]).
- Prove that the image and the preimage of a variety of complexity at most $M$ under a regular map of complexity at most $M$ are constructible sets of complexity $O_M(1)$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Composition]).
- Prove that for varieties $V, W$ of complexity at most $M$ and a subvariety $S$ of $V \times W$ of complexity at most $M$ with $\dim S < \dim V + \dim W$, for $O_M(1)$-generic $v \in V$ the fibre $\{w \in W : (v,w) \in S\}$ has complexity $O_M(1)$ and dimension $< \dim W$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Slicing lemma]).

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Lemma 4.2, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
