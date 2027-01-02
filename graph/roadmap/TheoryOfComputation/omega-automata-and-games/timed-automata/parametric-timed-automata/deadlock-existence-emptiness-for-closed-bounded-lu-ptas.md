# Deadlock-existence emptiness of closed bounded L/U parametric timed automata is undecidable

No algorithm decides whether some parameter valuation gives a parametric timed automaton a deadlocked maximal run, already for closed bounded L/U automata with three clocks and two parameters.

**Theorem.** The deadlock-existence-emptiness problem is undecidable for closed bounded L/U-PTAs, with at least $3$ clocks and $2$ parameters: no algorithm decides, given such an automaton $\mathcal{A}$, whether the set of parameter valuations $v$ within the bounds for which $v(\mathcal{A})$ has a finite maximal run is empty. Automata, runs and deadlocked runs are as in [parametric timed automata](parametric-timed-automata.md).

Deadlock-existence emptiness is equivalent to the universality of "all maximal runs are infinite".

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The proof reduces the halting problem of a two-counter machine. It starts from the encoding used for [cycle-existence emptiness](cycle-existence-emptiness-of-parametric-timed.md) and turns it into an L/U automaton by replacing each comparison $x = a$ of a clock with the parameter by $x \le a^+ \wedge x \ge a^-$, with a lower-bound parameter $a^-$ and an upper-bound parameter $a^+$; a new initial gadget first ensures $a^- \le a^+$, and a new location reachable from the halting location is arranged so that the deadlock property forces $a^- = a^+$. The extra location is reached by unguarded transitions, and the parameters are bounded in $[0, 1]$. Those gadgets are given in the source's figures, so this breakdown does not state them; a page for the encoding and a page for the equivalence between a deadlocked run and the machine halting would complete it.

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); read in arXiv:2004.09171v4 ([arXiv](https://arxiv.org/abs/2004.09171v4)), which carries the journal's own header and pagination 31:1–31:41, so its numbering is the published one: Theorem 5.8 of Section 5.3 with its proof.
