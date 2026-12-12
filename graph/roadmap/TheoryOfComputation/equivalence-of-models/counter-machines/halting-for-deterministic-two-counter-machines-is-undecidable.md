# Halting for deterministic two-counter machines is undecidable

A deterministic two-counter Minsky machine has a finite set of control states with an initial state and a halting sink state, and two counters ranging over $\mathbb{N}$. From every nonhalting state, it either has one transition that increments one counter, or two transitions that respectively decrement a positive counter and test that the counter is zero. Started in the initial state with both counters equal to $0$, it has a unique run. There is no algorithm that, given such a machine, decides whether this run reaches the halting state.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)

## Proof depends on

- [Every partial recursive function is computed by a two-counter program](partial-recursive-functions-are-computed-by-two-counter-programs.md)
- [Halting is undecidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, Englewood Cliffs, NJ, 1967, Chapter 14.
- R. Niskanen, I. Potapov and J. Reichert, "Undecidability of Two-Dimensional Robot Games", *41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016)*, LIPIcs 58, article 73, 2016, [doi:10.4230/LIPIcs.MFCS.2016.73](https://doi.org/10.4230/LIPIcs.MFCS.2016.73), §2, pp. 73:3–73:4 (the deterministic machine model, zero-counter initial configuration, and the explicit halting-undecidability statement).
