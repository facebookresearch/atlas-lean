# Recurring computations of two-counter machines as models of HyperLTL sentences

Let $M$ be a nondeterministic [two-counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md) with instructions $1, \dots, n$. Let $P = \{ x, c, d, q_1, \dots, q_n \}$. For a configuration $(i, C, D)$ of $M$ and a number $m \in \mathbb N$ let $t_m(i, C, D)$ be the trace over $P$ in which $x$ holds exactly at the time $m$, $c$ exactly at the time $C$, $d$ exactly at the time $D$, $q_i$ exactly at the time $0$, and the other $q_j$ never. It is ultimately periodic, as its letters are empty from some time on.

There is a computable map that assigns to each $M$ a [HyperLTL](../hyperltl.md) sentence $\chi_M$ over $P$, whose models are exactly the sets

$$
\{ t_m(K_m) : m \in \mathbb N \}, \qquad (K_m)_{m \in \mathbb N} \text{ a recurring computation of } M .
$$

So the following are equivalent: $M$ has a recurring computation; $\chi_M$ has a model; $\chi_M$ has a model that consists of ultimately periodic traces.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)

## Proof depends on

- [The eventually operator of LTL](../../linear-temporal-logic/eventually.md) and [the always operator of LTL](../../linear-temporal-logic/always.md), for $\mathbf F$ and $\mathbf G$ in the sentence.
- [Eventually periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md), for the traces $t_m(K)$, constant from some time on.
- Over a nonempty set of traces, the prenex sentence is equivalent to the conjunction of its separately quantified parts: the universal variables $\pi,\pi'$ are shared by the universal parts, the existential witnesses $\pi'',\pi'''$ occur only in their own clauses, and for a fixed $\pi$ the witnesses can be recovered by choosing any $\pi'$ (plain text).
- Induction on the time $m$, for one trace at every time, and, in $\mathbb N$, a set of times that is unbounded is infinite, for recurrence (plain text).
- An explicit finite syntactic construction from the instruction list of $M$ is computable (plain text).

## Expansion

- Formalize the statement.

## Related topics

- [Marked HyperLTL traces encode recurring triangular tilings](triangular-tilings-to-hyperltl.md): a similar reduction from tilings
- [Recurring two-counter computations reduce to single-globally specifications](../temporal-safety-and-liveness-in-hyperltl/recurring-machines-to-single-globally.md)

## Sources

The statement and its proof are derived here.
