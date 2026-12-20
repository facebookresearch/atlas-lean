# A prefix correspondence solution is equivalent to nonuniversality of the start state

For any finite list of pairs $(u_i,v_i)$ of nonempty words over a finite alphabet, let $X$ be the distinguished state of its [three-state automaton](prefix-correspondence-automaton.md). The instance has a prefix Post correspondence solution if and only if $X$ is not universal: there exists a pair of infinite tape words that no run from $X$ spells.

## Proof sketch

Suppose there is a solution. Let $s,t$ be its prefix-comparable index words and let $w=u(s)=v(t)$ be their common output. On any input beginning on the first tape with the longer of $s,t$ and on the second with $w\#$, the first move must choose $U$ or $V$: both prescribed words match, so neither mismatch loop at $X$ applies. A run choosing $U$ must keep reading top words along $s$; one choosing $V$ must keep reading bottom words along $t$. Each reaches $\#$ at a word boundary, where its state has no move. The two runs need not reach that boundary after the same number of indices.

Conversely, suppose there is no solution. At $X$, take a loop when possible. Otherwise, for the remaining tapes $i_1i_2\cdots\mid y$, both $u_{i_1}$ and $v_{i_1}$ are prefixes of $y$. Avoid $U$ if $y$ starts with $u_{i_1}\cdots u_{i_k}\#$ for some $k\ge1$; use the analogous rule for $V$ and the bottom words. Both choices cannot be ruled out: the first $\#$ would end both concatenations, giving a prefix correspondence solution on two prefixes of the same index tape. In $U$ or $V$, take any available move. Getting stuck there would mean encountering $\#$ after matching words ever since the last departure from $X$, exactly the choice that was ruled out. Thus the strategy supplies an infinite run on each configuration.

## Depends on

- [The prefix Post correspondence problem](prefix-post-correspondence.md)
- [The three-state automaton of a prefix correspondence instance](prefix-correspondence-automaton.md)
- [Universal states](is-universal.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, [“Undecidable properties of self-affine sets and multi-tape automata”](https://doi.org/10.1007/978-3-662-44522-8_30), *MFCS 2014*, LNCS 8634, pp. 352–364; [arXiv:1401.0705v2](https://arxiv.org/abs/1401.0705v2), proof of Theorem 2.5, the equivalence following transitions (1)–(6).
