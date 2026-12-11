# The halting reduction for nested-recurrence calculability

Celaya and Ruskey's decision problem fixes the recurrence $A$ of equation (6):

$$
\begin{aligned}
A(n)={}&A\bigl(n-4-A(A(n-4))\bigr)+4A\bigl(A(n-2)\bigr)\\
       &+A\bigl(2A(n-4-A(n-2))+A(n-4)\bigr).
\end{aligned}
$$

Its input is a finite set of initial conditions specifying integer values at nonnegative indices; the question is whether $A$ is calculable at every nonnegative index. Section 7 identifies equation (6) as the recurrence in the paper's undecidability conclusion.

## Expansion

The remaining reduction concerns halting, rather than the simulation of individual steps. In §4, immediately before Theorem 1, the authors distinguish these: if the simulating reverse tag system halts, the ordinary tag system halts, but the reverse tag system can continue after the ordinary system has stopped. A completion should identify a source for an effective reduction from an undecidable halting problem to halting of the reverse systems used in §§5–6, with equivalence of the two halting answers. The step simulation alone is not that equivalence.

## Depends on

- [Decidability by multi-stack machines](../decidable-and-recognizable-predicates/tm2-decidable.md)
- [Calculability of a recurrence from initial conditions](recurrence-calculability.md)
- [Reverse tag systems](reverse-tag-system.md)

## Proof depends on

- [Tag systems emulate Turing machines](../../equivalence-of-models/tag-systems/tag-systems-emulate-turing-machines.md)
- [Halting is undecidable](../halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Simulation of an ordinary 2-tag step by a reverse tag system](simulating-a-tag-step.md)
- [Calculability of the parity recurrence and reverse tag halting](parity-calculability-and-halting.md)
- [Interleaving the parity recurrence in a single nested recurrence](interleaved-recurrence-calculability.md)

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), abstract (the decision problem), §4 before Theorem 1 (direction of the halting implication), §5 after Theorem 2, §6, equation (6) and Theorem 3, and §7.
