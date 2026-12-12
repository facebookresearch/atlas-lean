# Blank-tape halting of single-tape machines is undecidable

No multi-stack machine decides, from a primitive recursive encoding of a deterministic single-tape Turing machine
$M$, whether $M$ halts from its all-blank initial configuration. Given an encoded pair $(M, w)$, one can computably
construct a machine $M_w$ that starts from a blank tape, writes $w$, and then simulates $M$ on $w$; thus $M_w$ halts
from the blank tape if and only if $M$ halts on $w$. The complement, blank-tape nonhalting, is undecidable as well.

## Depends on

- [Halting of a single-tape machine](tm0-halts-on.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](exists-not-tm2-decidable-tm0-halts-on.md)
- [Mapping reductions are computed by multi-stack machines](../halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../decidable-and-recognizable-predicates/not.md)

## Sources

- P. Linz, *An Introduction to Formal Languages and Automata*, 6th ed., Jones & Bartlett Learning, 2017,
  Chapter 12, "The Blank-Tape Halting Problem" and Figure 12.3; the publisher's companion
  [Chapter 12 slides](https://www.cs.csustan.edu/~mmartin/teaching/CS4410F18/Linz_CH12.pdf), dated 2018-11-26
  and read 2026-12-12, spell out the construction of $M_w$ and the equivalence of the two halting instances.
