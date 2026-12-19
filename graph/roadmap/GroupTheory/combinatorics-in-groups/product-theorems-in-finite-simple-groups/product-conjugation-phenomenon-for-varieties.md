# Product-conjugation phenomenon for varieties

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$. Let $V,W \subseteq \mathbf{G}$ be algebraic varieties of complexity at most $M$ with

$$
0 < \dim V,\dim W < \dim \mathbf{G}.
$$

Then at least one of the following alternatives holds:

1. $\mathbf{G}$ contains a proper [normal](../../group-basics/normal-subgroup.md) algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension.
2. For $O_M(1)$-generic $a \in \mathbf{G}$, there exists an essential product $(V^a \cdot W)^{\mathrm{ess}}$ of $V^a := a^{-1}Va$ and $W$ with dimension strictly greater than $\dim W$.

Here $O_M(1)$ denotes a bound depending only on $M$.

For a variety $X$ of complexity at most $M$, a property $P(x)$ holds for **$M$-generic points** of $X$ if there is a subvariety $U \subseteq X$ of complexity $M$ with $\dim U < \dim X$ such that $P(x)$ holds for every $x \in X \setminus U$. Such a set $X \setminus U$ is called **$M$-Zariski open**. The terms **$O_M(1)$-generic** and **$O_M(1)$-Zariski open** mean $M'$-generic and $M'$-Zariski open, respectively, for some $M' \ge 1$ bounded solely in terms of $M$.

For an integer $M \ge 1$, a **constructible set of complexity at most $M$** over $k$ is a Boolean combination of at most $M$ projective varieties, each of complexity at most $M$.

For varieties $V \subseteq \mathbb{P}^n(k)$ and $W \subseteq \mathbb{P}^m(k)$ and an integer $M \ge 1$, a map $f:V \to W$ is **regular with complexity at most $M$** if $V$ and $W$ each have complexity at most $M$ and $V$ can be covered by varieties $V_1,\ldots,V_r$, each of complexity at most $M$, with $r \le M$, such that for every $1 \le j \le r$, $f(V_j)$ is contained in a standard affine chart $\mathbb{A}^m_{i_j}(k) \subseteq \mathbb{P}^m(k)$ and, in this chart, $f|_{V_j}$ has the form $(P_{j,1}/Q_{j,1},\ldots,P_{j,m}/Q_{j,m})$. Here $P_{j,\ell},Q_{j,\ell}:k^{n+1} \to k$ are homogeneous polynomial maps with $\deg(P_{j,\ell})=\deg(Q_{j,\ell}) \le M$, and each $Q_{j,\ell}$ is nonvanishing on $V_j$, for every $1 \le \ell \le m$. Here $\mathbb{A}_i^m(k)$ is the complement in $\mathbb{P}^m(k)$ of the hyperplane on which the $i$th homogeneous coordinate vanishes.

Let $B \ge 1$, let $X,Y$ be varieties of complexity at most $B$, and let $\phi:X \to Y$ be a regular map of complexity at most $B$. An **essential range** of $\phi$ is a subvariety $R \subseteq Y$ with $\dim R \le \dim X$ for which there is an $O_B(1)$-Zariski open subset $X' \subseteq X$ satisfying both conditions:

1. **Generic mapping:** $\phi(X') \subseteq R$.
2. **Generic fibres:** for every $r \in R$, the set $\{x \in X':\phi(x)=r\}$ is constructible, has complexity $O_B(1)$, and has dimension at most $\dim X-\dim R$.

Here $O_B(1)$ denotes a bound depending only on $B$. An **essential product** of $V$ and $W$ is an essential range of the regular multiplication map

$$
V \times W \longrightarrow \mathbf{G}, \qquad (v,w) \longmapsto vw.
$$

For the essential product $(V^a \cdot W)^{\mathrm{ess}}$ in alternative 2, the domain of this map is $V^a \times W$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

None.

## Expansion

- Define varieties of complexity at most $M$: sets $V\setminus W\subseteq\mathbb P^n(k)$ where $V$ and $W$ are projective varieties of complexity at most $M$, that is, common zero sets in $\mathbb P^n(k)$ of $m$ homogeneous polynomials of degree at most $M$ with $0\le n,m\le M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define algebraic groups of complexity at most $M$: varieties of complexity at most $M$ that are groups whose multiplication and inversion are regular maps of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of algebraic groups).
- Prove that for varieties $V, W$ of complexity at most $M$ and a regular map $\phi: V \to W$ of complexity at most $M$ there are an $O_M(1)$-Zariski open subset $V' \subseteq V$ and a subvariety $W' \subseteq W$ of dimension at most $\dim V$ such that $\phi(V') \subseteq W'$ and, for every $w \in W'$, the set $\{v \in V' : \phi(v) = w\}$ is a constructible set of complexity $O_M(1)$ and dimension at most $\dim V - \dim W'$ (Breuillard, Green and Tao, 2011, Section 3, dimension lemma).

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Lemma 3.12, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21 (2011), no. 4, 774–819, Section 3, Definition “Varieties,” item 4, Definition “Regular map,” Definition “Generic points,” the dimension lemma, and essential products, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
