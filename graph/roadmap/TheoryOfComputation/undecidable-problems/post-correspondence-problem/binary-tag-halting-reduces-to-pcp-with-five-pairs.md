# Halting of a binary tag system reduces to the Post correspondence problem with five pairs

There is an algorithm that, given integers $\beta \ge 2$ and $l \ge \beta - 1$ and symbols
$u_0, \dots, u_l \in \{b, c\}$, computes five pairs of words $(r_1, v_1), \dots, (r_5, v_5)$ over $\{0, 1\}$ such that the
following are equivalent:

1. the tag system with deletion number $\beta$ and rules $b \to b$ and $c \to u_0 u_1 \cdots u_l b$ halts when it is
   started on the word $u_{\beta - 1} u_\beta \cdots u_l b$;
2. the [Post correspondence problem](pcp.md) for the five pairs has a solution.

## Expansion

- Check the statement and the alphabet of the pairs against the proof of Theorem 11 of the source.
- State the encoding of $b$ and $c$ by words over $\{0, 1\}$ and the five pairs, and add a page for the invariant that
  relates the common part of the two concatenations to the words of the tag system.

## Depends on

- [The Post correspondence problem](pcp.md)
- [Tag systems](../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd
  Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015,
  doi:10.4230/LIPIcs.STACS.2015.649, Definition 10 and the proof of Theorem 11 (not read; unverified).
