# Two-counter halting reduces to determinizability at some initial counter

From a two-counter Minsky machine $M$ started with both counters at zero one can construct a one-counter net $A$ such that $M$ halts if and only if $A$ is $\exists$-determinizable: for some $c\in\mathbb N$ and some deterministic one-counter net $D$ over the same alphabet, $\mathcal L(A,c)=\mathcal L(D,0)$.

## Construction

Start with the net $B$ of the initial-value universality construction, whose input alphabet contains a separator `#`. Add two fresh letters `$` and `%` that behave in $B$ just as `#` does. Take the union of this extended net and the two-branch net $G$ over the same alphabet.

## Depends on

- [Two-counter machines started with zero counters](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

- [The one-counter net for two-counter halting](two-counter-halting-net.md)
- [The two-branch net has no deterministic equivalent at any initial counter](two-branch-counter-gadget.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.2, proof of Theorem 9 and Figure 3, pp. 18:7–18:8.
