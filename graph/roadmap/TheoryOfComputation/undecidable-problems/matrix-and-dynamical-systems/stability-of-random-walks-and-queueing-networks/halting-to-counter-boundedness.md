# From two-counter halting to bounded counters

Gamarnik's undecidability theorem for two-counter halting includes positive return: the initial and halting configurations are the same triple $(s_0,0,0)$, and the question is whether it is reached again after at least one update. Gamarnik and Katz recall a reduction from halting to boundedness of the two counters.

For the walk argument, an expansion should identify how to pass from the usual halting problem to this positive-return problem and then give the transformation from halting to boundedness. Specify the finite table and starting state of the **output** machine: its halting target must be its own zero-counter starting configuration. Show how boundedness of both output counters decides whether the input machine returns. The bounds range through the first positive return of the output machine if there is one, and over all times otherwise.

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)
- [Stability of a two-counter computation](two-counter-stability.md)

## Proof depends on

None.

## Sources

- D. Gamarnik, [*Mathematics of Operations Research* 32 (2007), 257–265](https://doi.org/10.1287/moor.1060.0247), read in [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §4, Theorem 1 and the paragraph after it (halting with coincident start and target); §5, pp. 8–10 (positive return of the machine and the encoding at the origin).
- D. Gamarnik and D. Katz, “On deciding stability of multiclass queueing networks under buffer priority scheduling policies,” *Annals of Applied Probability* 19 (2009), 2008–2037, [doi:10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597). [arXiv:0708.1034v2](https://arxiv.org/abs/0708.1034v2), §3.1, Theorem 2 (halting), and §3.2, the paragraph before Definition 2 (reduction from halting).
