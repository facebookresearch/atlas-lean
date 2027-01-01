# Eventual exclusion of leading terms killed by the whole ideal

Let $R$ be a commutative Noetherian ring with identity and $I$ an ideal of $R$. Fix $a\in I$ such that multiplication by $a$ is injective on $R$. All powers are ordinary ideal powers, with $I^0=R$.

An Artin–Rees index for the principal ideal $(a)$ with respect to $I$ is an integer $c\ge 0$ such that

$$
(a)\cap I^t=I^{t-c}\bigl((a)\cap I^c\bigr)\qquad(t\ge c).
$$

Such an index exists. In the associated graded ring $G=\bigoplus_{j\ge 0}G_j$, where $G_j=I^j/I^{j+1}$, put

$$
G_+=\bigoplus_{j\ge 1}G_j,\qquad A=\{u\in G:uG_+=0\}.
$$

The ideal $A$ is homogeneous and $A\cap G_j=0$ for all sufficiently large $j$. Let $D$ be the largest $j$ with $A\cap G_j\ne 0$ if $A\ne 0$, and set $D=-1$ if $A=0$.

For every such index $c$, every integer $n\ge\max\{1,c+D\}$, and every $z\in R$,

$$
zI\subseteq I^{n+1}\quad\Longrightarrow\quad z\in I^n.
$$

## Depends on

- [Ideal of a ring](../../ideal.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Regular ideal](regular-ideal.md)
- [Ordinary powers by submodule multiplication](ordinary-powers-by-submodule-multiplication.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Associated graded ring of the adic filtration](../../../../local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-associated-graded.md)

## Proof depends on

- [Artin–Rees lemma](../../../../local-rings/adic-and-derived-completion/artin-rees-lemma.md), for existence of the index.
- [The adic associated graded ring is Noetherian](../../../../local-rings/adic-and-derived-completion/adic-completion/artin-rees-and-krull-intersection/noetherian-associated-graded.md)
- [Colon of two ideals](../../operations-on-ideals/colon-ideal.md)
- [How the colon changes under inclusion](../../colon-ideals-and-ideal-quotients/changing-the-two-arguments.md), for $(a)\subseteq I$.
- [Adic symbol](../../../../local-rings/filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-symbol.md)

## Sources

- L. J. Ratliff, Jr. and David E. Rush, [*Two Notes on Reductions of Ideals*](https://www.iumj.indiana.edu/IUMJ/FTDLOAD/1978/27/27062/pdf), *Indiana University Mathematics Journal* **27** (1978), 929–934, proof of Theorem 2.1, last paragraph of p. 929 and opening display and paragraph of p. 930, with the two exponents renamed; proof of (2.3.2), p. 931 (not read; unverified), for context only.
- The statement with this graded bound is derived here.
