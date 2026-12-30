# Verifying a multi-tape time bound below n+1 at some length is decidable

Let $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfy $T(n_0) < n_0 + 1$ for some $n_0 \in \mathbb{N}$ (no computability or monotonicity of $T$ is assumed). In the model of [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md), number the cells of the input tape so that an input of length $n$ is on the cells $0, \dots, n - 1$ and the input head starts on cell $0$:

1. If a deterministic multi-tape Turing machine $M$ halts in at most $\lfloor T(k) \rfloor$ steps on every input of length $k \le n_0$, then on every input $w$ of length $|w| \ge n_0$ it never reads past cell $n_0 - 1$ of its input tape before halting, and its exact running time on $w$ equals its running time on the length-$n_0$ prefix of $w$. In particular, for every $n > n_0$, the worst-case running time of $M$ over inputs of length $n$ equals the finite constant $T_* = \max_{|u| = n_0} t_M(u) \le \lfloor T(n_0) \rfloor$.
2. Consequently, the verification problem $\mathrm{HALT}_{T(n)}$ is decidable: $M \in \mathrm{HALT}_{T(n)}$ if and only if $M$ halts within $\lfloor T(k) \rfloor$ steps on every input of length $k \le n_0$ and $T_* \le \min_{n > n_0} \lfloor T(n) \rfloor$, which depends on $T$ only through the finite hardcoded tuple $(n_0, \lfloor T(0) \rfloor, \dots, \lfloor T(n_0) \rfloor, \min_{n > n_0} \lfloor T(n) \rfloor)$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Time-bounded multi-tape machine](../../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Decidability by multi-stack machines](../../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking both parts against the source at the locator below, with its conventions on the start of the input head and on
the number of steps. It then has pages for

- part 1: a run of at most $n_0$ steps reads only the first $n_0$ cells, so the machine behaves in the same way on two inputs with a common prefix of
  length $n_0$;
- a machine that decides, from the code of $M$ and the finite tuple in part 2, whether $M \in \mathrm{HALT}_{T(n)}$.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 3, Lemma 3.1 and its proof.
