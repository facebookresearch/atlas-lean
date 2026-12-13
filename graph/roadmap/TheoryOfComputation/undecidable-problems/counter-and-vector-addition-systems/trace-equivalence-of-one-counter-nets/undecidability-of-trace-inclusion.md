# Undecidability of trace inclusion for one-counter nets

Let $A$ and $B$ be nondeterministic one-counter nets over the same finite action alphabet. Given their finite transition tables, a control state $p$ of $A$, a control state $q$ of $B$, and counter values $m,n\in\mathbb N$, no algorithm decides for all such inputs whether

$$
T_A(p,m)\subseteq T_B(q,n).
$$

Here $T_A(p,m)$ contains the finite action words executable from $(p,m)$, with no condition on the final configuration; likewise for $B$. Undecidability already holds when $m=n=0$: the reduction of Hofman, Mayr and Totzke starts both counters at zero.

## Depends on

- [Finite traces of a one-counter net process](finite-traces-of-a-net-process.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Containment of complete min-cost automata is undecidable](min-cost-containment-is-undecidable.md)
- [Encoding weighted containment by unit counter steps](encoding-weighted-containment-by-unit-counter-steps.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), §7, Theorem 20 and its proof (trace inclusion, with both constructed processes starting at zero).
- P. Hofman and P. Totzke, [“Trace inclusion for one-counter nets revisited”](https://doi.org/10.1016/j.tcs.2017.05.009), *Theoretical Computer Science* 735 (2018), 50–63; [authors’ version](https://arxiv.org/abs/1404.5157v2), introduction and §2, Definition 2.
