# Diffusion approximation: tightness and a well-posed limit martingale problem give process-level convergence

Let $E$ be a compact metric space and $T>0$. For each $N$ let $(Y^N_k)_{k\ge0}$ be an $E_N$-valued Markov chain, $E_N\subseteq E$, and define the rescaled process

$$X^N_t=Y^N_{\lfloor tM_N\rfloor},\qquad 0\le t\le T,$$

with a time scale $M_N\to\infty$ (generations per unit of time; any state scaling is built into the embedding $E_N\subseteq E$). Let $A$ be an operator with $\mathcal D(A)\subseteq C(E)$ and $\mu$ a probability measure on $E$. Assume:

1. the laws of $X^N$ in the [Skorokhod space](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) $D([0,T],E)$ are tight, and $X^N_0\Rightarrow\mu$;
2. every subsequential limit in law of $(X^N)$ solves the $(A,\mu)$ [martingale problem](martingale-problems-generic-definition.md) on $[0,T]$;
3. the $(A,\mu)$ martingale problem has at most one solution in $D([0,T],E)$ (in law), for instance by [duality](uniqueness-for-martingale-problems-on-a-metric-space-by-duality.md).

Then $X^N\Rightarrow X$ in $D([0,T],E)$, where $X$ is the unique solution. If the laws of $X^N$ are C-tight, $X$ has continuous paths.

## Expansion

Cover compactness of the path laws, identification of subsequential limits, uniqueness in law, and the separate C-tightness condition for continuity. For the neutral Wright–Fisher example, distinguish the [generator normalization](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/diffusion-limit-of-the-wright-fisher-model/tendsto-wf-generator.md) ($M$ gene copies, $M$ generations per unit of time, coefficient $x(1-x)/2$) from convergence of the processes.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [D([0,T],E) is Polish for Polish E](../../convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Borel sigma-algebra of D equals the coordinate sigma-algebra; fdd determine laws](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 3, Theorem 2.2 (Prokhorov on complete separable metric spaces); Chapter 4, Theorem 8.10 (a related compactness and martingale-problem uniqueness argument on the infinite horizon); Chapter 10, §1, equations (1.12), (1.20), and (1.22)–(1.27) (Wright–Fisher sampling, the time convention and uniform generator approximation, with $M=2N$ gene copies in their notation).
