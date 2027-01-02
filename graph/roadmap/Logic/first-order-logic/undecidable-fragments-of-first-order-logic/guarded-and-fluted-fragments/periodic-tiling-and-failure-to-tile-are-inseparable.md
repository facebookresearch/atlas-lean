# Periodic tiling and failure to tile are recursively inseparable

**Theorem (Berger, Gurevich and Koryakov).** Among finite [grid tiling systems](grid-tiling-system.md), the following two sets of codes are [recursively inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md):

- systems admitting a [periodic tiling](periodic-natural-number-grid-tiling.md) of $\mathbb N^2$;
- systems admitting [no tiling](natural-number-grid-tiling.md) of $\mathbb N^2$.

In other words, no algorithm that halts on every input accepts all systems in the first set and rejects all systems in the second. There is no requirement on its answer for systems that tile only nonperiodically.

For the coding, number the tiles from $0$ to $n-1$ for $n\geq 0$. Use a natural-number code for $n$ and the two $n\times n$ Boolean adjacency matrices, with computable encoding and decoding and decidable code validity. No position has a prescribed tile.

## Depends on

- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)
- [Recursive inseparability](../../../model-theory/undecidable-theories/recursively-inseparable.md)

## Proof depends on

- [The two halting outcomes on the blank tape are recursively inseparable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/the-two-halting-outcomes-are-recursively-inseparable.md)
- [Machines with two halting states reduce to grid tiling systems](machines-with-two-halting-states-reduce-to-grid-tilings.md)
- [Computable maps preserving both sides of an inseparable pair](../../../model-theory/undecidable-theories/map.md)

## Expansion

The two results that the proof needs have pages, listed first above: the inseparability of the two halting outcomes, and an effective assignment of a grid tiling system to each machine with two halting states. The theorem follows from them by the page on computable maps. What remains is the construction behind the assignment; its page names the steps.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, doi:10.1007/978-3-642-59207-2; authors' copy, §3.1.1, Definitions 3.1.2 and 3.1.5 and Theorem 3.1.7 with the reduction property, pp. 89–90; C. Allauzen and B. Durand, Appendix A of the same book, §§A.1 and A.5, pp. 407 and 419–420. The matrix coding is a convention of this page.
