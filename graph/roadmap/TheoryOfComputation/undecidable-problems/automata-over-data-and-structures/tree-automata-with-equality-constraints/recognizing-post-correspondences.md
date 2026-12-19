# Recognizing Post correspondences with subterm constraints

The proof task is to specify an effective construction taking each binary Post correspondence instance $P$ to a finite ranked tree automaton $A_P$ with subterm constraints, and to justify both directions: every nonempty matching tile sequence must give an accepting run, and every accepting run must yield a nonempty matching sequence for the same instance.

In the construction outlined by Comon et al., tile $i$ has words $u_i,v_i$ and a step adds a ternary node above the previous tree. Write $1^m$ for $m$ successive first-child steps and use a dot for concatenation of addresses. The guard compares $1\cdot 1^{|u_i|}$ with $2\cdot1$, and $3\cdot 1^{|v_i|}$ with $2\cdot3$. These tests compare the tails below the two new word segments with the two outer subterms of the preceding tree. A final transition also tests $1=3$; the seed is not final.

A complete expansion supplies finite word-reading transitions for the two prescribed segments of the *same* tile, and establishes the correspondence for the whole input class, including any preprocessing required by the construction.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Encoding a sequence of Post tiles as a ranked tree](post-tile-sequence-trees.md)
- [Ranked tree automata with equality and disequality constraints](guarded-ranked-tree-automata.md)

## Proof depends on

None.

## Sources

- H. Comon et al., [*Tree Automata Techniques and Applications*](https://florent-jacquemard.github.io/files/tata.pdf), November 18, 2008, proof of Theorem 4.2.10, pp. 120–121, especially Figure 4.2 and the guards on the two transitions out of $h$.
