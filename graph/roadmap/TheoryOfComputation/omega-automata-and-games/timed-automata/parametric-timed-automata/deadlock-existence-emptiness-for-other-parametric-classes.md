# Deadlock-existence emptiness stays undecidable for the wider parametric classes

Dropping the closure or the bounds, or the L/U restriction, does not recover decidability.

**Corollary.** The deadlock-existence-emptiness problem is undecidable for open bounded L/U-PTAs, for L/U-PTAs, for bounded PTAs and for PTAs, with at least $3$ clocks and $2$ parameters. Automata and deadlocked runs are as in [parametric timed automata](parametric-timed-automata.md).

The source obtains each case from the construction behind the closed bounded result: for the open bounded automata the lower-bound parameter may be confined to a half-open interval, and the bounds on the parameters are not needed, since for larger valuations a gadget may block and lead to the location from which the system is deadlock-free. The bounded and unbounded general cases follow from the class inclusions, every L/U automaton being a parametric timed automaton.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Deadlock-existence emptiness of closed bounded L/U parametric timed automata is undecidable](deadlock-existence-emptiness-for-closed-bounded-lu-ptas.md)

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); read in arXiv:2004.09171v4 ([arXiv](https://arxiv.org/abs/2004.09171v4)), which carries the journal's own header and pagination 31:1–31:41, so its numbering is the published one: Corollary 5.9 of Section 5.3 with its proof.
