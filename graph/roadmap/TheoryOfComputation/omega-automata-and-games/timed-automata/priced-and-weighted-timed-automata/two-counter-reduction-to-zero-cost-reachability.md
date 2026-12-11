# From two-counter reachability to a run of cost zero

The proposed reduction takes a two-counter machine with a designated target
configuration and effectively constructs a four-clock priced timed automaton
with locations $q,q'$. Its required equivalence is this: the machine reaches
its target from its initial instruction with both counters zero if and only if
some finite run from $q$, with all clocks zero, reaches $q'$ at cost exactly
zero. The decision problem to which the reduction is directed asks whether
such a run exists for a given automaton and pair of locations. The waiting
prices are nonnegative polynomials in the clock values and the delay, given by
their rational coefficients; the question is whether any algorithm decides
this problem on all such inputs.

## Expansion

In Bhave, Krishna and Trivedi's construction, $x$ and $y$ initially encode
the counter values $c$ and $d$ as $1-2^{-c}$ and $1-2^{-d}$, and $w=z=0$.
A zero test uses a clock guard. For an increment or a positive decrement of
$c$, Figures 1–2 use a squared waiting price at $l_0$. The intended wait is
$(1-x)/2$ for increment and $2^{-(c-1)}$ for decrement. The exit from $l_1$
tests $z=1$. The intended output at $l_2$ has the updated encoding in $w$,
the original encoding of $d$ in $y$, and $x=z=0$. The construction exchanges
the roles of the input and output clocks when composing instructions.

An expansion needs a source-backed simulation in both directions: each
machine step must have a zero-cost simulation, and every zero-cost run
reaching the target must represent a machine computation. This includes the
other counter's clock, its resets at $1$, and the price of each delay when a
self-loop is taken. The final paragraph of §3 describes scaling the constants
so that the specified initial and target valuations have integer coordinates;
the configuration tests and the choice of clocks at module boundaries also
belong in the reduction.

## Depends on

- [Reachability by a run of cost exactly zero](reachability-by-a-run-of-cost-zero.md)
- [Dyadic clock encoding of a counter](dyadic-clock-encoding-of-a-counter.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A clock guard tests an encoded counter for zero](zero-test-for-an-encoded-counter.md)
- [The zero-price delay for a counter increment](zero-price-delay-for-a-counter-increment.md)
- [The zero-price delay for a counter decrement](zero-price-delay-for-a-counter-decrement.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- Devendra Bhave, Shankara Narayanan Krishna and Ashutosh Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §3, Figures 1–2 and proof of Theorem 2.1, pp. 69–70 ([version 1](https://arxiv.org/abs/1612.04976v1)).
