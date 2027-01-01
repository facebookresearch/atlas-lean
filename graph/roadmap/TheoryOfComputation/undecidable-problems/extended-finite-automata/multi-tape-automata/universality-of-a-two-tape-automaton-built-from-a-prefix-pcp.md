# Universality of a two-tape automaton built from a prefix Post correspondence instance

**Lemma (Jolivet and Kari, Theorem 2.5, from its proof).** Let $(u_1, v_1), \dots, (u_n, v_n)$ be an instance of the [prefix Post correspondence problem](prefix-post-correspondence-problem.md) over a finite alphabet $B$, a list of pairs of nonempty words over $B$, and let $\#$ be a symbol not in $B$. Let $\mathcal{M}$ be the $2$-tape automaton, in the sense of [multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md), on the alphabet $A_1 \times A_2$ with $A_1 = \{1, \dots, n\}$ and $A_2 = B \cup \{\#\}$, with the three states $X$, $U$ and $V$, whose transitions are the following, for every index $i \in A_1$. Here $q \xrightarrow{i \mid w} r$ is the transition from $q$ to $r$ that reads $i$ on the first tape and the nonempty word $w$ over $A_2$ on the second.

1. $X \xrightarrow{i \mid u_i} U$ and $U \xrightarrow{i \mid u_i} U$.
2. $X \xrightarrow{i \mid v_i} V$ and $V \xrightarrow{i \mid v_i} V$.
3. $U \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than $u_i$, is not a prefix of $u_i$ and does not begin with $\#$.
4. $X \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than $u_i$ and is not a prefix of $u_i$.
5. $V \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than $v_i$, is not a prefix of $v_i$ and does not begin with $\#$.
6. $X \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than $v_i$ and is not a prefix of $v_i$.

Then the state $X$ is [universal](is-universal.md) in $\mathcal{M}$ if and only if the instance has no solution of the prefix Post correspondence problem.

## Depends on

- [Multi-tape automata on infinite words](multi-tape-automata-on-infinite-words.md)
- [Universal states](is-universal.md)
- [The prefix Post correspondence problem](prefix-post-correspondence-problem.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape automata*, in *Mathematical Foundations of Computer Science 2014*, Lecture Notes in Computer Science 8634, pp. 352–364, Springer, 2014, doi:10.1007/978-3-662-44522-8_30 (not read; unverified); read in arXiv:1401.0705v2 ([arXiv](https://arxiv.org/abs/1401.0705v2)), whose numbering is used: Section 2.3, the definition of universal states, and Theorem 2.5 with its proof, pp. 4–5.
