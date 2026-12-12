# Undecidability of trace equivalence for one-counter nets

Let $A$ and $B$ be nondeterministic one-counter nets over the same finite action alphabet. There is no algorithm that takes their finite transition tables, control states $p$ of $A$ and $q$ of $B$, and counter values $m,n\in\mathbb N$, and decides on every input whether

$$
T_A(p,m)=T_B(q,n).
$$

Equality means that each finite action word executable from either process is also executable from the other. There is no accepting-state condition in either net.

## Depends on

- [Finite traces of a one-counter net process](finite-traces-of-a-net-process.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of trace inclusion for one-counter nets](undecidability-of-trace-inclusion.md)
- [Reducing trace inclusion to trace equivalence](inclusion-reduces-to-equivalence.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), §7, Theorem 20 (trace equivalence) and the opening of its proof.
