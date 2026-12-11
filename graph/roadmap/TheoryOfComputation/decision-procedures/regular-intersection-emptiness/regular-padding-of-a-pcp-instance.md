# A regular family of bounds for a Post correspondence instance

Let $(a_1,b_1),\ldots,(a_n,b_n)$, with $n\ge 1$, be a Post correspondence instance over a finite alphabet $\Sigma$. Use distinct fresh separator symbols $\#$ and $\diamond$ outside $\Sigma$, neither of them a binary digit of the bound. Let $R$ be the language described by the regular expression

$$
a_1\#\cdots\#a_n(\#a_n)^*\diamond b_1\#\cdots\#b_n(\#b_n)^*\diamond\{0,1\}^*.
$$

The two stars after the lists repeat their respective last entries; the final field ranges over binary words. Here $\diamond$ is the separator written as a dollar sign in the source. The language $R$ meets the bounded Post correspondence filter if and only if the original, unbounded instance has a solution. Repeating the last pair does not change solvability, because a pair may already be chosen repeatedly. The longer lists permit a larger bound $K$.

## Depends on

- [The bounded Post correspondence filter](bounded-pcp-filter.md)
- [The Post correspondence problem](../../undecidable-problems/post-correspondence-problem/pcp.md)
- [Language denoted by a regular expression](../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §4, proof of Theorem 3 (p. 5).
