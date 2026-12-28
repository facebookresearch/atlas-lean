# One-clock parametric timed automata express divisibility of parameters

Let $\Theta$ be a finite set of parameters and let $(\theta_1, \theta'_1), \dots, (\theta_m, \theta'_m)$ be pairs of parameters. One can compute a
[discrete-time parametric timed automaton](parametric-timed-automata-with-one-clock-and-ptctl.md) $\mathsf{A}$ with one clock, a state
$q_0$ and atomic propositions $\sigma_1, \dots, \sigma_m$ such that for every valuation $v \colon \Theta \to \mathbb{N}$:

1. some run of $\mathsf{A}$ under $v$ starts at the configuration $(q_0, 0)$;
2. for each $j$ with $v(\theta'_j) > 0$, the formula $(0 = 0)\, \mathsf{EU}_{= \theta'_j}\, \sigma_j$ holds at $(q_0, 0)$ under $v$ if and only if
   $v(\theta_j)$ divides $v(\theta'_j)$.

The guards compare the clock only with the parameters $\theta_1, \dots, \theta_m$.

## Expansion

A good expansion treats the case of one pair on a page of its own and adds the merging of finitely many such automata at their
initial states.

## Depends on

- [Discrete-time parametric timed automata with one clock, and parametric timed CTL](parametric-timed-automata-with-one-clock-and-ptctl.md)

## Sources

- The result is derived here. A similar automaton with one parametric clock is used in V. Bruyère and J.-F. Raskin, "Real-time
  model-checking: parameters everywhere", *Logical Methods in Computer Science* 3(1), paper 7, 2007,
  doi:[10.2168/LMCS-3(1:7)2007](https://doi.org/10.2168/LMCS-3(1:7)2007), the proof of Theorem 3.2 in the numbering of
  arXiv:cs/0701138v2 (not read; unverified).
