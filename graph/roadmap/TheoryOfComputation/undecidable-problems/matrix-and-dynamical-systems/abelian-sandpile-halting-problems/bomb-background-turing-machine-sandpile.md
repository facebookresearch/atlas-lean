# A sandpile on ℤ³ that simulates a Turing machine over a bomb background

For every single-tape Turing machine and input tape one can compute a [periodic-plus-finite sandpile on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md) and a period $n \ge 1$ of its periodic part such that

1. every vertex with at least two coordinates divisible by $n$ (an edge or corner vertex of its cell) has five chips, every vertex with exactly one coordinate divisible by $n$ (a face vertex) has at least four chips, and every vertex has at least three chips;
2. the origin topples at least once if and only if the machine halts on that tape.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

- [Bomb lemma for sandpiles on ℤ³](sandpile-bomb-lemma.md)

## Proof sketch

Start from the periodic fuse circuit of Sections 2 and 3 of the source that simulates the machine, one cell of the period-$n$ pattern per tape square and time step, built so that it adds at most two chips to a body vertex and at most one to a face vertex outside its wires and gates, and none to an edge or corner vertex. Then add chips to every vertex without chips: five on every edge and corner vertex, four on every face vertex and three on every body vertex. Finally add alarm wires that fire when the machine enters a final state, each connected to the corner vertex of its cell. If the machine halts, an alarm wire sets off a corner vertex, and the [bomb lemma](sandpile-bomb-lemma.md), translated to that corner, makes every vertex, the origin included, topple (relative to any corner $c$, a vertex with at least two coordinates equal to those of $c$ has at least two coordinates divisible by $n$, and one with exactly one such coordinate is a face, edge or corner vertex, so the chip counts of item 1 give the lemma's hypotheses); if it never halts, no alarm fires and the origin does not topple.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); numbering of arXiv:1508.00161v2: Section 7 (the construction: face, edge, corner and body vertices of the period-$n$ domain, the chip counts and the alarm wires) and the proof of Theorem 4, which states that "we can build a periodic+finite sandpile with five chips on every edge and corner vertex, at least four chips on every face vertex, and at least three chips on every body vertex, for which the origin topples if and only if the Turing machine halts with that tape".
