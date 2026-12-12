# Testing a universal–existential condition by infinite output

Let $S(n,k,i)$ be a computable relation on natural numbers, and let $A$ be the
$\Pi^0_2$ set of those $n$ for which every $k$ has a witness $i$ with
$S(n,k,i)$. For each $n$ the following binary output program $p_n$ writes
$1^{n+1}0$ regardless of membership in $A$. Its output is the infinite string
$1^{n+1}0^\infty$ if and only if $n\in A$. Here $1^{n+1}$ is a block of
$n+1$ ones and $0^\infty$ an infinite tail of zeros.

For $k=0,1,2,\ldots$ in order, the program tests $i=0,1,2,\ldots$ until
$S(n,k,i)$ holds, then writes one more zero and goes on to the next $k$.
A search with no witness runs forever without writing another symbol: finite
output does not require that the program halt.

## Depends on

- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Monotone output machines](solomonoff-s-prior-and-the-measure-mixture.md)

## Proof depends on

None.

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), proof of Theorem 4: Eq. (5), the program $p_n$, and its infinite-output criterion.
