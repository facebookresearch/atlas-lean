# LTL checks a counter-machine step and its countdown

Let $M$ be a nondeterministic two-counter machine with $n\ge 1$ instructions labeled $\ell_1,\ldots,\ell_n$, operating on two natural-number counters. Each instruction either increments one counter or decrements it with saturation at zero, then chooses one of two specified target labels; tests one counter for zero and goes to the specified label for that outcome without changing either counter; or halts, with no successor. All target labels are among the $n$ instruction labels, and a counter not updated by an instruction keeps its value. One can compute an LTL formula $\psi_M$ over the two copies of the configuration alphabet whose satisfying traces are exactly the valid pairs for which the second ordinary configuration is a one-step successor of the first in $M$ and the following countdown condition holds: if the first instruction is not $\ell_1$, the first countdown is the second countdown plus one. At $\ell_1$, there is no restriction on the second countdown beyond validity of its encoding.

## Depends on

- [Trace encoding of counter configurations](counter-configuration-trace-encoding.md)
- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", LICS 2022, doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 2.5 and Appendix A, proof of Theorem 3.11.
