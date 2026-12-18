# Symmetric Post correspondence problem

Let $A$ be a finite alphabet with at least two letters, and let $A^*$ be the set of all finite words in $A$, including the empty word, with concatenation. An instance of the symmetric Post correspondence problem over $A$ is a nonempty finite set $I \subseteq A^* \times A^*$ such that every $(u,v) \in I$ has $u \ne v$ and $(v,u) \in I$. The decision problem asks whether there is a sequence $(u_1,v_1),\ldots,(u_n,v_n)$ of members of $I$, with $n$ a positive integer and repetitions allowed, for which $u_1\cdots u_n=v_1\cdots v_n$. Such a sequence is a solution.

## Depends on

- [Word](../decision-problems-in-semigroups/word.md)

## Proof depends on

None.

## Sources

- J.-C. Birget and A. L. Talambutsa, "The symmetric Post correspondence problem, and errata for the freeness problem for matrix semigroups", International Journal of Algebra and Computation 32 (2022), 1261–1274, doi:10.1142/S0218196722500540; arXiv:2112.02408v2, Section 1, p. 1.
