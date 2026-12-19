# A total zero-test table preserves reachability of a program’s halt label

Consider a deterministic two-counter program with initial label $s_0$ and a single halt label $h$. Both counters start at zero. Every label other than $h$ either increments one counter and jumps, or branches on one counter, leaving it at zero on the zero branch and decrementing it on the positive branch. The other counter does not change. There is no instruction at $h$.

Write its instructions as rows indexed by the current label and the two bits that say which counters are positive. The next label and the two counter changes are as follows:

- For an increment, every bit pair selects the increment and its successor label.
- For a conditional decrement, the bit for the tested counter selects the branch. The zero branch has changes $(0,0)$; the positive branch subtracts one from the tested counter only. The other bit is immaterial.
- At $h$, every bit pair selects $h$ with changes $(0,0)$. This represents the self-loop at each terminal configuration, not a test that the counters are zero.

The run of the program from $(s_0,0,0)$ reaches its halt label if and only if the run of this total table from the same configuration visits a configuration $(h,c_1,c_2)$ for some $c_1,c_2\in\mathbb N$. The observation is a visit to $h$, including at time zero; the total table itself does not stop there.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)

## Proof depends on

None.

## Sources

- R. Niskanen, I. Potapov and J. Reichert, [“Undecidability of Two-Dimensional Robot Games”](https://doi.org/10.4230/LIPIcs.MFCS.2016.73), MFCS 2016, §2, p. 73:4, the instruction cases, zero initial counters and halt-label reachability in the paragraphs **before** Theorem 1.
- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, Definition 18, p. 48:12, for the table notation.
- R. van Glabbeek, B. Luttik and N. Trčka, [“Computation Tree Logic with Deadlock Detection”](https://arxiv.org/pdf/0912.2109v2), *Logical Methods in Computer Science* 5(4:5), 2009, §2, p. 5, Definition 2.2 and the paragraphs following it: adding a self-loop at each deadlock preserves the truth of state formulas in that semantics. Here the state formula is existential eventuality, with the proposition that the label is $h$.
