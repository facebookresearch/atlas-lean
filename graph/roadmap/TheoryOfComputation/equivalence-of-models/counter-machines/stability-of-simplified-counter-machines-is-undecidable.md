# Stability of simplified counter machines is undecidable

Stability stays undecidable for counter machines whose change of counters at each step is determined by the state they move to.

A [counter machine](stability-of-counter-machines-is-undecidable.md) $(S, \Gamma)$ is *simplified* if there are functions $\alpha : S \times \{0, 1\}^2 \to S$ and $\beta : S \to \{-1, 0, 1\}^2$ with

$$
\Gamma\big(s, \mathbf 1\{z_1 > 0\}, \mathbf 1\{z_2 > 0\}\big) = \Big(\alpha\big(s, \mathbf 1\{z_1 > 0\}, \mathbf 1\{z_2 > 0\}\big),\ \beta\big(\alpha(s, \mathbf 1\{z_1 > 0\}, \mathbf 1\{z_2 > 0\})\big)\Big),
$$

so that the new state depends on the old state and on which counters are positive, but the change of the counters depends only on the new state.

**Theorem (Gamarnik and Katz).**

1. For every counter machine and every state $s$ of it, a simplified counter machine and a state $s^*$ of that machine can be constructed such that the simplified machine is stable from $(s^*, 0, 0)$ if and only if the given machine is stable from $(s, 0, 0)$ (Proposition 1 of the source).
2. No algorithm [decides](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given a simplified counter machine and a state $s^*$, whether it is stable from the configuration $(s^*, 0, 0)$ (Corollary 1).

## Depends on

- [Stability of counter machines is undecidable](stability-of-counter-machines-is-undecidable.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Stability of counter machines is undecidable](stability-of-counter-machines-is-undecidable.md)

## Sources

- David Gamarnik and Dmitriy Katz, "On deciding stability of multiclass queueing networks under buffer priority scheduling policies", *The Annals of Applied Probability* 19(5), 2009, pp. 2008–2037, doi:[10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597); read in arXiv:0708.1034v2 ([arXiv](https://arxiv.org/abs/0708.1034v2)), the reprint of the published article, whose numbering is used here: Section 3.2, Definition 2, Proposition 1 with its proof and Corollary 1.
