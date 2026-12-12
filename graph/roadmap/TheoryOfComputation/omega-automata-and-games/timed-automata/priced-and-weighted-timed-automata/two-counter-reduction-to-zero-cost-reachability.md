# From two-counter reachability to a run of cost zero

A machine in §3 has a finite program, two natural-number counters, an initial
instruction $\ell_0$, and a terminal instruction HALT. Each nonterminal instruction
increments or decrements a specified counter and jumps to a specified
instruction, or tests whether a counter is positive or zero and branches
without changing either counter. A configuration is the current instruction together
with the two counter values. A prescribed triple $(\ell_*,c_*,d_*)$ is
reachable if a finite prefix of the run from $(\ell_0,0,0)$ ends at that
triple: the instruction and **both** counter values must match.

The proposed reduction must effectively construct a four-clock priced timed
automaton with locations $q,q'$ such that this triple is reachable if and
only if some finite run from $q$, with all clocks zero, reaches $q'$ at cost
exactly zero. The designated target uses the clock encodings $1-2^{-c_*}$
and $1-2^{-d_*}$ of the two prescribed counter values. The target decision
problem asks whether such a run exists, given the automaton and two locations.
The waiting prices are nonnegative polynomials in the clock values and the
delay, given by their rational coefficients.

## Expansion

Halting asks whether the run reaches HALT with *any* counter values. To use
halting undecidability here, one still needs a reduction from halting to
reachability of a prescribed triple in this machine model. The two questions
do not have the same target condition.

In the local clock names of Figures 1–2, $x$ and $y$ encode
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
