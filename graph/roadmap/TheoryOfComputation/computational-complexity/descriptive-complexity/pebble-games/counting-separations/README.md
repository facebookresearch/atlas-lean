# Both gaps around weak bijective equivalence

For every integer $k\ge 3$ both of the following hold for finite nonempty simple undirected graphs.

1. There exist $G,H$ with $G\equiv_C^{k-1} H$ but $G\not\equiv_C^{<k} H$.
2. There exist $G',H'$ with $G'\equiv_C^{<k} H'$ but $G'\not\equiv_C^k H'$.

Here the integer superscripts mean agreement on counting sentences using that many variable
names at most. The superscript $<k$ means a winning strategy for II in the weak bijective
$k$-pebble game. The two existential claims do not require the same witnesses.

## Idea

The weak game keeps at most $k-1$ pairs between rounds. When the board is full, player II
knows which pair will leave before choosing a bijection, but the new pair is tested against
the old board before anything is removed. The two comparisons ask what this rule can
distinguish at either end of the interval from $k-1$ to $k$ variables.

## Statements

- [Weak bijective play distinguishes graphs that agree in $C^{k-1}$](lower.md)
- [Consistent flips in the bijective game on complete graph companions](consistent-flips-in-the-bijective-game.md)
- [Transferring pebbles to a star in the weak bijective game](transferring-pebbles-to-an-incident-star.md)
- [Encoding vertex colors with leaves in two bijective games](encoding-vertex-colors-with-leaves.md)
- [Counting logic with $k$ variables distinguishes graphs that agree in weak bijective play](upper.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.1.2, pp. 31–32, Definition 5.12 and Observation 5.13; §5.2, Theorem 5.17(1)–(2), p. 37.
