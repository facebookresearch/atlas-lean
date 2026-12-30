# Space hierarchy theorem for space-constructible bounds

If $f$ and $g$ are space-constructible, $g(n) \ge \log n$ and $f(n) = o(g(n))$, then $\mathsf{DSPACE}(f(n)) \subsetneq \mathsf{DSPACE}(g(n))$. In particular $\mathsf{L} \subsetneq \mathsf{PSPACE}$.

## Depends on

- [Deterministic space classes on multi-tape machines](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md), for $\mathsf{DSPACE}(f(n))$
- [Is Space Constructible](../../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/quantum-interactive-proofs-in-polynomial-space/is-space-constructible.md), for space-constructible bounds
- [Deterministic logarithmic space](../../../complexity-classes/time-and-space-complexity-classes/log-space.md), for $\mathsf{L}$
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../../computability/exists-computable-code.md)

## Expansion

This page becomes ready once:

- Space-efficient universal simulation (proof prerequisite; not yet stated): a fixed multi-tape machine that, given the code of a multi-tape machine $M$ and an input $w$, simulates $M$ on $w$ within a number of work-tape cells bounded by a constant depending only on $M$ times the number of cells $M$ visits on $w$, plus the cells needed to hold the code of $M$, together with a step counter in the same space that stops runs longer than the number of configurations within that space.

## Sources

- R. E. Stearns, J. Hartmanis and P. M. Lewis II, "Hierarchies of memory limited computations", *Proceedings of the 6th IEEE Symposium on Switching Circuit Theory and Logical Design*, 1965
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of January 2007, <https://theory.cs.princeton.edu/complexity/>, Theorem 3.2
