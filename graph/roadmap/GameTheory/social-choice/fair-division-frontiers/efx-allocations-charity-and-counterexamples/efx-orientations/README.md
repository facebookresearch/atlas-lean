# NP-completeness of EFX orientation

For some natural number $h > 1$ fixed independently of the input, there is a polynomial-time many-one reduction from CNF satisfiability to deciding whether a finite simple graph with symmetric additive weights in $\{1,h\}$ has an EFX orientation. It preserves the answer on every bit string, including malformed inputs. The orientation problem belongs to NP for every fixed natural number $h$.

## Idea

In an orientation, each edge goes to one endpoint. Both endpoints give it the same weight, and other agents give it no value. An agent values a bundle by adding the weights of its incident edges in that bundle. Envy-freeness up to any good (EFX) means that no agent prefers another agent's bundle to its own after any single good is removed from the other bundle.

Unlike an [unrestricted EFX allocation](../efx-graphical-valuations.md), an [EFX orientation need not exist](../../../../not-yet-classified/part-02/efxgraphical-valuations/exists-graphical-not-efx-orientation.md). NP-completeness separates two questions: can a short certificate of existence be checked efficiently, and is the decision problem at least as hard as [CNF satisfiability](../../../../../TheoryOfComputation/np-completeness/cook-levin/np-hardness-of-binary-index-sat/sat-dec-np-hard.md)?

## Statements

- [SAT reduces to EFX orientation even with symmetric weights](sat-reduces-to-efx-orientation.md)
- [EFX orientation belongs to NP](efx-orientation-mem-np.md)
- [EFX orientation with two edge weights](efx-orientation-dec.md)

## Sources

- G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, [*EFX Allocations on Graphs*](https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/fair-allocations-on-graphs.pdf), authors' version of 15 March 2025, §§2–3, Definition 1, Example 1, Theorem 2 and Figure 2 (pp. 3–6). The reduction in the paper starts from circuit satisfiability and uses a fixed large weight without specifying its value or a bit encoding.
