# Time-bounded EF-emptiness of parametric timed automata is undecidable

No algorithm decides whether some parameter valuation lets a parametric timed automaton reach a target location within a
fixed time bound, already with three clocks and two rational-valued parameters.

Let $\mathcal{A}$ be a [parametric timed automaton](parametric-timed-automata.md), with parameter valuations in
$\mathbb{Q}_{\ge 0}$ and dense time. *Time-bounded* EF-emptiness asks, given $\mathcal{A}$, a target location and a rational constant
$T \ge 0$, whether the set of parameter valuations $v$ such that $v(\mathcal{A})$ has a run reaching the target within total
elapsed time at most $T$ is empty.

**Theorem.** The EF-emptiness problem is undecidable over bounded time for PTAs with three clocks and two parameters.

## Remarks

The source's claims beyond the statement above.

- Theorem 3.12, proof: “The system is studied over 1 time unit (i.e. T = 1)”.
- Section 3.5: “This result was already mentioned in [Jov13]; however, we provide here a full (and different) proof. Most importantly, this result will then be used to prove the undecidability of the problems considered earlier in this section in the time-bounded setting too.”

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- É. André, D. Lime, N. Markey, "Language preservation problems in parametric timed automata", *Logical Methods in Computer Science* 16(1), article 5, 2020, doi:[10.23638/LMCS-16(1:5)2020](https://doi.org/10.23638/LMCS-16(1:5)2020). Numbering of the version read, arXiv:1807.07091v3: Theorem 3.12 and Section 3.5 (problems over bounded time).
