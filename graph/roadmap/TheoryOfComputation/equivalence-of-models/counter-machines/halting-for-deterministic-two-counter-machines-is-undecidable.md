# Halting for deterministic two-counter machines is undecidable

A deterministic two-counter Minsky machine has a finite set of control states with an initial state and a halting sink state, and two counters ranging over $\mathbb{N}$. From every nonhalting state, it either has one transition that increments one counter, or two transitions that respectively decrement a positive counter and test that the counter is zero. Started in the initial state with both counters equal to $0$, it has a unique run. There is no algorithm that, given such a machine, decides whether this run reaches the halting state.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every partial recursive function is computed by a two-counter program](partial-recursive-functions-are-computed-by-two-counter-programs.md)
- [Halting is undecidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290), Theorem Ia, p. 449 (two-register universality), and §4.1, pp. 450–452 (the recursively unsolvable blank-input halting problem used with that universality).
- R. Niskanen, I. Potapov and J. Reichert, "Undecidability of Two-Dimensional Robot Games", *41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016)*, LIPIcs 58, article 73, 2016, [doi:10.4230/LIPIcs.MFCS.2016.73](https://doi.org/10.4230/LIPIcs.MFCS.2016.73), §2, p. 73:4 (the deterministic two-counter model, zero-counter initial configuration, and recalled halting-undecidability statement).
