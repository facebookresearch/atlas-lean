# Factor intersection for regular relations is undecidable

Fix a finite alphabet $\Sigma$ with at least two letters. A *factor* (or *subword*) of $v$ is a contiguous word $u$ such that $v=xuy$ for some $x,y\in\Sigma^*$. This is not the scattered-subsequence relation: a factor may not skip letters.

**Theorem.** Given a nondeterministic finite automaton recognizing a binary regular relation $R\subseteq\Sigma^*\times\Sigma^*$ by right-padded convolution, it is undecidable whether $R$ contains a pair $(u,v)$ with $u$ a factor of $v$. This holds even over $\{0,1\}$ and uses the ordinary factor relation, allowing empty words.

## Proof idea

In the [suffix construction](suffix-intersection-undecidability.md), let $B_i$ denote the delimited encoding of configuration $C_i$ and $B'_i$ that of $D_i$, a proposed successor of $C_{i-1}$. Write $d$ for the delimiter `#`: every block starts and ends with one $d$ and contains none in its interior. One may give the machine a compulsory initial step so every accepting history has $m\ge 1$ transitions. Replace the two tracks by

$$
u=d^2 B'_1\cdots B'_m d^2,\qquad v=B_0\,d\,B_1\cdots B_m d^2.
$$

The inserted symbols shift the paired transition checks by at most two positions; a finite automaton can buffer those symbols, so the marked relation is still regular. The word $u$ begins and ends with $d^3$. In $v$ there are just two such runs: at the junction after $B_0$ and at the very end. A factor match must use both, so it is a suffix match and forces $B'_i=B_i$ for every $i$. Conversely, an accepting history gives the indicated factor. Merely observing that every suffix is a factor would not give this equivalence.

Over a binary alphabet the block boundaries can also be made recognizable. For example, number the letters by distinct bit strings $b_1\ldots b_k$ of one fixed length and encode a letter as $11\,0b_1\cdots 0b_k\,0$. In a concatenation of these codes, $11$ occurs only at the start of a codeword. An occurrence of the nonempty coded $u$ therefore decodes to a genuine factor; the uniform code still lets a finite automaton read the two tracks block by block.

## Depends on

- [Regular relations](regular-relations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A regular relation of linear bounded automaton configuration pairs](regular-lba-configuration-pairs.md)
- [Suffix intersection for regular relations is undecidable](suffix-intersection-undecidability.md)

## Sources

- P. Barceló, D. Figueira and L. Libkin, “Graph Logics with Rational Relations,” *Logical Methods in Computer Science* 9(3), paper 1 (2013), [doi:10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9%283%3A1%292013). [arXiv:1304.4150v2](https://arxiv.org/abs/1304.4150v2), §5.1, Theorem 5.1 (subword case), pp. 12–14, in particular the extra delimiters and binary encoding on p. 14.
