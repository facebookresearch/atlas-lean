# Cycle-existence emptiness of parametric timed automata is undecidable

No algorithm decides whether some parameter valuation gives a parametric timed automaton an infinite run, already for
bounded automata with three clocks and one parameter.

**Theorem.** The cycle-existence-emptiness problem is undecidable for PTAs, and for bounded PTAs, with at least $3$ clocks
and $1$ parameter: no algorithm decides, given such an automaton $\mathcal{A}$, whether the set of parameter valuations $v$
such that $v(\mathcal{A})$ has an infinite maximal run is empty. Automata and runs are as in
[parametric timed automata](parametric-timed-automata.md).

For L/U-PTAs the problem is decidable, and PSPACE-complete. Cycle-existence emptiness is equivalent to the universality of
"all maximal runs are finite".

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness of two-counter machines is undecidable](two-counter-machine-boundedness-undecidable.md)
- [One-parameter PTA encoding of a two-counter machine](one-parameter-pta-encoding-of-2cm.md)
- [The one-parameter encoding simulates a two-counter machine for small parameter values](one-parameter-encoding-simulates-2cm.md)

## Proof sketch

Given a deterministic two-counter machine $M$, add to its [One-parameter PTA encoding of a two-counter machine](one-parameter-pta-encoding-of-2cm.md) $\mathcal{A}(M)$ an unguarded self-loop on $q_{\mathrm{halt}}$, so that a run reaching $q_{\mathrm{halt}}$ extends to an infinite run. By the [The one-parameter encoding simulates a two-counter machine for small parameter values](one-parameter-encoding-simulates-2cm.md): for $a = 0$ every run is blocked in the initial gadget; if the counters of $M$ are unbounded, then for every $a > 0$ every run blocks in an increment gadget; and if they are bounded, then for small enough $a > 0$ the run follows the computation of $M$ and is infinite, either because the computation is infinite or because it reaches $q_{\mathrm{halt}}$ and loops there. Hence some parameter valuation, which may be taken in $[0, 1]$, gives an infinite run exactly when the counters of $M$ stay bounded, and the automaton has three clocks and one parameter; boundedness is undecidable.

## Sources

- É. André, D. Lime and O. H. Roux, "Reachability and liveness in parametric timed automata", *Logical Methods in Computer Science* 18(1), article 31, 2022, doi:[10.46298/lmcs-18(1:31)2022](https://doi.org/10.46298/lmcs-18(1:31)2022); numbering of the version read, arXiv:2004.09171v4: Theorem 5.7 (cycle-existence emptiness, undecidable for bounded PTAs with at least $3$ clocks and $1$ parameter) with its proof, which adds a self-loop on $q_{\mathrm{halt}}$ to the construction of Theorem 4.1; Theorem 5.6 (decidable and PSPACE-complete for L/U-PTAs); Section 2.5 (the boundedness problem).
