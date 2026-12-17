# Independent systems on three unknowns are bounded by two equation lengths

An independent system of constant-free word equations in three unknowns with a nonperiodic solution has at most the sum of the lengths of any two distinct equations, plus one, equations.

Let $\Xi=\{x_1,x_2,x_3\}$ and let $T=\{E_1,\dots,E_m\}$ be independent over $\Xi$ with a nonperiodic solution. For any distinct $E_i,E_j\in T$,

$$
m\le|E_i|+|E_j|+1.
$$

Here $|E|=|uv|$ for $E=(u,v)$. For $m=1$ the assertion about a pair is vacuous. For $m\ge2$, every equation in $T$ lies in a pair with another equation. Any subsystem of an independent system is independent, and each such pair shares the common nonperiodic solution, so the pair-balance theorem makes every equation in $T$ balanced. A periodic morphism $h(x)=t^{e_x}$ solves every balanced equation because the total exponent of $t$ is the same on both sides. Hence each independence witness is nonperiodic; its principal divisor still distinguishes the omitted equation and has linear rank $2$, so $T$ is strongly independent. The principal divisor of the common nonperiodic solution likewise supplies the common rank-$2$ solution used by the bound. Independently of the equation lengths, such a system has [at most 17 equations](../independent-systems-on-three-unknowns-are-bounded.md).

## Depends on

- [Independent systems of constant-free word equations](../independent-systems-of-word-equations.md)

## Proof depends on

- [Independent pairs on three unknowns with a nonperiodic solution are balanced](independent-pairs-on-three-unknowns-are-balanced.md)
- [Principal-solution factorization and the defect effect](principal-solution-factorization-and-defect.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)
- [Strongly independent systems are linearly bounded](strongly-independent-systems-are-linearly-bounded.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Corollary 24(1), with Theorem 21 and the balance discussion before Corollary 23
- Dirk Nowotka, Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", ICALP 2018, LIPIcs 107, Article 136 (2018), https://doi.org/10.4230/LIPIcs.ICALP.2018.136, Theorem 26 for the length-independent bound
