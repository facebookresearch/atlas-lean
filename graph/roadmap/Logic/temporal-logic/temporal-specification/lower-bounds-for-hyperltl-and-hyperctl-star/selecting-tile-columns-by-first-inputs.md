# Selecting tile columns by the first inputs

Let $T,H,V,I,J,F$ be finite quadrant tiling data with a first-column target. Use architecture $A_0$ with empty root direction, no white-box processes and two local strategies. One sees only $a$ and writes $c$, the other sees only $b$ and writes $d$. The environment controls $a,b$ independently. Each output at depth $m$ uses the local input history of length $m$.

From the finite tables one can compute a CTL formula and an LTL formula over $\{a,b,c,d\}$. For each formula separately:

- Unrestricted realizability is equivalent to existence of a tiling hitting the target.
- Finite-state realizability is equivalent to existence of such a tiling eventually periodic in both directions.

A first true input at depth $i+1$ requests column $i$. The output stream from that depth encodes the column from row zero onward. No request is needed at the root.

## Depends on

- [Quadrant tilings with a first-column target](quadrant-tilings-with-a-first-column-target.md)
- [Distributed architectures and uniform distributed synthesis](distributed-architectures-and-synthesis.md)
- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)
- [CTL formulas](../../computation-tree-logic/formula.md)

## Proof depends on

- [Satisfaction of CTL formulas](../../computation-tree-logic/satisfies.md)
- [Satisfaction of LTL formulas on ω-words](../../linear-temporal-logic/satisfies.md)

## Sources

Derived here. For the architecture and the undecidability result, see B. Finkbeiner and S. Schewe, *Uniform Distributed Synthesis*, LICS 2005, §5, Lemma 5.1, doi:10.1109/LICS.2005.53. The column construction is a separate reduction.
