# Independent systems on three unknowns are bounded by two unknown counts

An independent system of constant-free word equations in three unknowns with a nonperiodic solution is linearly bounded by the occurrences of any two distinct unknowns in its first equation.

Let $\Xi=\{x_1,x_2,x_3\}$ and let $T=\{E_1,\dots,E_m\}$ with $m\ge 1$ be independent over $\Xi$ with a nonperiodic solution. For every two distinct unknowns $x,y\in\Xi$,

$$
m\le2(|E_1|_x+|E_1|_y)+1.
$$

Here $|E|_x=|uv|_x$ for $E=(u,v)$. For $m=1$ the bound is immediate. For $m\ge2$, every equation in $T$ lies in a pair with another equation. Any subsystem of an independent system is independent, and each such pair shares the common nonperiodic solution, so the pair-balance theorem makes every equation in $T$ balanced. A periodic morphism $h(x)=t^{e_x}$ solves every balanced equation because the total exponent of $t$ is the same on both sides. Hence each independence witness is nonperiodic; its principal divisor still distinguishes the omitted equation and has linear rank $2$, so $T$ is strongly independent. The principal divisor of the common nonperiodic solution likewise supplies the common rank-$2$ solution used by the bound.

## Depends on

- [Independent systems of constant-free word equations](../independent-systems-of-word-equations.md)

## Proof depends on

- [Independent pairs on three unknowns with a nonperiodic solution are balanced](independent-pairs-on-three-unknowns-are-balanced.md)
- [Principal-solution factorization and the defect effect](principal-solution-factorization-and-defect.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)
- [Strongly independent systems with a rank-n-minus-one solution are balanced](strongly-independent-systems-are-balanced.md)
- [Strongly independent systems are linearly bounded](strongly-independent-systems-are-linearly-bounded.md)
- [Minors of balanced three-variable equations share one factor](minors-of-balanced-three-variable-equations.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Corollary 24(2), with Theorem 19, Lemma 18 and Corollary 23
- Aleksi Saarela, "Systems of word equations, polynomials and linear algebra: A new approach", *European Journal of Combinatorics* 47 (2015), 1–14, https://doi.org/10.1016/j.ejc.2015.01.005; read as arXiv:1401.7498v1, https://arxiv.org/abs/1401.7498v1, Corollary 6.4 for the earlier quadratic bound
