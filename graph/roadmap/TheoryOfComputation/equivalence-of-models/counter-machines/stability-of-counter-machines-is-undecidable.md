# Stability of counter machines is undecidable

No algorithm decides whether a deterministic two-counter machine, started with both counters at zero, keeps both counters bounded.

A *counter machine* $(S, \Gamma)$ has a finite set $S$ of states and two counters holding nonnegative integers $z_1, z_2$. Its update function

$$
\Gamma : S \times \{0, 1\}^2 \to S \times \{(-1, 0), (0, -1), (0, 0), (1, 0), (0, 1)\}
$$

maps the current state and the two bits recording which counters are positive to a new state and a change of at most one counter by one. It never decrements a counter equal to zero. From a configuration $(s, z_1, z_2) \in S \times \mathbb{Z}_+^2$ the machine determines its sequence of configurations $(s^t, z_1^t, z_2^t)$, $t = 0, 1, 2, \dots$. The machine is *stable* from that configuration if $\sup_t z_1^t < \infty$ and $\sup_t z_2^t < \infty$.

**Theorem.** No algorithm [decides](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given a counter machine $(S, \Gamma)$ and a state $s \in S$, whether the machine started in the configuration $(s, 0, 0)$ is stable.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](two-counter-machines-are-universal.md)

## Sources

- David Gamarnik and Dmitriy Katz, "On deciding stability of multiclass queueing networks under buffer priority scheduling policies", *The Annals of Applied Probability* 19(5), 2009, pp. 2008–2037, doi:[10.1214/09-AAP597](https://doi.org/10.1214/09-AAP597); read in arXiv:0708.1034v2 ([arXiv](https://arxiv.org/abs/0708.1034v2)), the reprint of the published article, whose numbering is used here: Section 3.1 (counter machines and Theorem 2, the halting problem) and Section 3.2 ("It is shown in [26] that determining whether a counter machine which started in a given configuration $(s_1, 0, 0)$ is stable is an undecidable problem, by a simple reduction to the halting problem").
