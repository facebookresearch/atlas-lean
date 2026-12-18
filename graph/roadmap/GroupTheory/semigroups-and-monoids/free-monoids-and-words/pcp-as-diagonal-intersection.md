# Binary Post correspondence as intersection with the diagonal

Let $a$ and $b$ be distinct letters, and let $W=\{a,b\}^*$ be the monoid of finite words in those letters under concatenation, with empty word $\varepsilon$. Multiply pairs in $W\times W$ by concatenating in each coordinate. For $S\subseteq W\times W$, write $\langle S\rangle$ for the set of all nonempty finite products of elements of $S$. Let $(u_i,v_i)_{i=1}^k$ be a finite list of Post correspondence dominoes in $W\times W$, where $k\ge 0$ and no domino equals $(\varepsilon,\varepsilon)$. The instance has a solution, meaning that there are $p\ge 1$ and indices $i_1,\ldots,i_p\in\{1,\ldots,k\}$ with $u_{i_1}\cdots u_{i_p}=v_{i_1}\cdots v_{i_p}$, if and only if

$$
\big\langle\{(u_i,v_i):1\le i\le k\}\big\rangle\cap\big\langle\{(a,a),(b,b)\}\big\rangle\ne\varnothing.
$$

## Depends on

- [The Post correspondence problem](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Domino (Post correspondence problem)](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)

## Proof depends on

None.

## Sources

- R. Dong, "Recent advances in algorithmic problems for semigroups", ACM SIGLOG News 10(4):3–23 (2023), doi:10.1145/3636362.3636365; arXiv:2309.10943v1, Section 3.3, Theorem 3.11 and Remark 3.12, p. 11.
