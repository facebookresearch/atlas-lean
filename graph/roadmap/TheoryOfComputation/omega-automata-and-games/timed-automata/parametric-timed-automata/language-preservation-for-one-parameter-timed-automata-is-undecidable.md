# Language preservation for one-parameter timed automata is undecidable

No algorithm decides, given a parametric timed automaton with one parameter and a reference valuation, whether some other
valuation yields the same untimed language.

Let $\mathcal{A}$ be a parametric timed automaton in the syntax of the source (see
[parametric timed automata](parametric-timed-automata.md): atomic constraints $x \bowtie p + c$, $x \bowtie c$ and
$p \bowtie c$ with ${\bowtie} \in \{<, \le, =, \ge, >\}$ and $c \in \mathbb{Z}$), and let $P$ be its set of parameters. Time is
continuous or discrete: clock values and delays lie in $T = \mathbb{R}_{\ge 0}$, as on that page, or in $T = \mathbb{N}$.
Independently, parameters are rational or integer: a parameter valuation is a map $v : P \to D$ with
$D = \mathbb{Q}_{\ge 0}$ or $D = \mathbb{N}$, where $0 \in \mathbb{N}$. Fix one of the four choices of $(T, D)$.
For a valuation $v$, the *untimed language* $\mathcal{L}(v(\mathcal{A}))$ is the set of (finite or infinite) action
sequences of the maximal runs of $v(\mathcal{A})$, and the set of *untimed traces* $\mathrm{Traces}(v(\mathcal{A}))$ is the
set of their sequences of pairs (location, action).

The *language preservation problem* asks, given $\mathcal{A}$ and a parameter valuation $v : P \to D$, whether there is a
valuation $v' : P \to D$ with $v' \neq v$ and $\mathcal{L}(v'(\mathcal{A})) = \mathcal{L}(v(\mathcal{A}))$.

**Theorem.** The language preservation problem for PTAs with one parameter is undecidable, both over discrete and over
continuous time, and both for integer and for rational parameter valuations, that is, for each of the four choices of $(T, D)$.

## Remarks

The source's claims beyond the statement above. Propositions 3.4–3.5 also rule out deciding either direction of strict or weak inclusion and, for finite prefixes, those comparisons and equality. For deterministic one-clock automata allowing integral affine parameter bounds (Definition 5.1), Theorem 5.7 computes all preserving valuations.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

First the halting problem of deterministic two-counter machines is reduced to EF-emptiness: the automaton uses four clocks,
a tick $t$ reset every $p$ time units, clocks $x_1, x_2$ equal to the counter values when $t = 0$, and a clock $z$ counting the
simulated steps, so that the parameter $p$ bounds the length of the simulated computation and the counter values. The halting
location is reachable for some valuation iff the machine halts; otherwise every run deadlocks once $z$ exceeds $p - 1$. For
language preservation, every transition is labeled by one letter $a$; for $p = 0$ the automaton accepts $\{a^\omega\}$ through
a separate loop. For $p > 0$ a run that simulates the machine faithfully continues with an infinite $a$-loop only after reaching
the halting location. A run that misses an update can instead enter the auxiliary $a$-loop described below, without a simulated
halt; this loop is added for language preservation and is not part of the reduction to EF-emptiness. With the reference
valuation $p = 0$, some other valuation preserves the language iff the machine halts: if it halts after $n$ steps, take
$p = n + 1$; if it does not halt, then for every $p > 0$ the faithful run ends and leaves a finite maximal word, even when other
runs are infinite. The construction works unchanged over discrete time and for integer parameters.

The guards have to take care of three details. A clock $x_1$ or $x_2$ that has reached $p$ must be reset before the next tick is
taken and before its value is tested, because $p$ and $0$ stand for the same counter value there. A tick needs $z > 0$, so that
the step count does not start again at $0$ when it reaches $p$. And a run that misses the moment of a counter update must not
end there, since it would add a finite word also when the machine halts. Every simulated step begins with the update of $z$,
which is reset when $z = p - 1$; a run in which $z$ already exceeds $p - 1$ ends here. After this reset, once $z$ has reached $p$
before the counter update, an edge labeled $a$ leads to a location with an $a$-loop. There is no such edge before the reset:
with it the faithful run would not end either when the machine does not halt.

## Sources

- É. André, D. Lime, N. Markey, "Language preservation problems in parametric timed automata", *Logical Methods in Computer Science* 16(1), article 5, 2020, doi:[10.23638/LMCS-16(1:5)2020](https://doi.org/10.23638/LMCS-16(1:5)2020). Numbering of the version read, arXiv:1807.07091v3: Remark 2.1 (discrete time and integer parameters), Theorem 3.1 (language preservation), Lemma 3.2 (the reduction to EF-emptiness), Propositions 3.4 and 3.5 (inclusion variants), Definition 2.7 (the problems), and Definition 5.1 and Theorem 5.7 (extended one-clock PTAs).
