# Wright–Fisher martingale-problem solutions under the usual augmentation

Let $T>0$ and let $X$ be a process with continuous paths that, with respect to its natural filtration $(\mathcal F^X_t)_{t\in[0,T]}$, solves on $[0,T]$ one of the Wright–Fisher martingale problems: the [Wright–Fisher diffusion with selection](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) on $[0,1]$, the [Wright–Fisher diffusion with selection and two-way mutation](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md) on $[0,1]$, or the problem on the simplex for the [K-allele Wright–Fisher generator](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md), with test functions $f\in C^2$. Because the state space is compact, each pair $(f,Lf)$ restricted to it is bounded and continuous. Then, by [the preservation of martingale problems under the usual augmentation](martingales-and-martingale-problems-are-preserve.md), $X$ solves the same martingale problem with respect to the usual augmentation $(\mathcal F^{X,\mathrm{aug}}_t)_{t\in[0,T]}$, and the [hitting times of closed sets](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md) by $X$, such as fixation times and exit times of $[a,1-a]$, remain stopping times for the augmentation.

## Depends on

- [Filtrations, adapted processes and stopping times](filtrations-and-stopping-times.md)
- [Natural filtration](../../stochastic-processes/filtrations/filtration-natural.md)
- [Martingales indexed by a preordered set](../martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Martingale problems, including the formulation by test pairs](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Usual augmentation on $[0,T]$ and the preservation theorem](martingales-and-martingale-problems-are-preserve.md)
- [Martingale problem for the Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Martingale problem for the Wright–Fisher diffusion with selection and two-way mutation](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)

## Proof depends on

- [Restriction of a continuous map to a subspace](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-restriction-to-a-subspace.md)
- [The right-continuous version of a filtration at a maximal index](../../stochastic-processes/filtrations/right-continuous-at-a-maximal-index.md)
- [Heine–Borel for the interval](../../../Topology/metric-spaces/heine-borel.md)
- [Compactness of the simplex of weights on $K$ points](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Norm bound for a map continuous on a compact set](../../../Topology/compactness/norm-bound-on-a-compact-set.md)
- [Hitting times of closed sets for continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Hitting times of open sets under a right-continuous filtration](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-in-metric-spaces.md)

## Expansion

Match the hypotheses of parts 2 and 3 of the [preservation theorem](martingales-and-martingale-problems-are-preserve.md), without reproving it.

1. **Paths and initial law.** Use the continuous-path problem with initial law $\mu=\operatorname{Law}(X_0)$. Both interval solution definitions require continuity at every sample point. On the simplex, continuity of the paths is a hypothesis on $X$, not a property of the generator.
2. **Time interval.** The hypothesis concerns $[0,T]$ itself. For data on $[0,\infty)$, restrict each path to $[0,T]$. For each test $f$ write $M^f$ for the compensated process in the [martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md). Check adaptedness of $X$ and $M^f$, integrability of each $M^f_t$ and, for $0\le s\le t\le T$, the identities

    $$\mathcal F^X_s=\sigma(X_r:0\le r\le s),\qquad \mathbb E[M^f_t\mid\mathcal F^X_s]=M^f_s\quad\text{almost surely}.$$

    Form the augmentation on this interval: at $T$ use the completed $\mathcal F^X_T$, not information from times after $T$. A source is still needed for the passage from the full martingale problem to the restricted one.

3. **Test pairs.** Check continuity of $f$ and $Lf$ on the whole state space before applying the compact-set bound to each component. The selection-only result below covers $L_\sigma f$ for every $f\in C^2(\mathbb R)$. Two continuity checks still need sources: $Lf$ on $[0,1]$ including both endpoints for the [two-way mutation generator](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md), and $Lf$ on the simplex including its faces for the $K$-allele generator. In the latter case use the derivatives of the ambient $C^2$ extension specified by the generator.
4. **Stopping times.** Match fixation to the closed-set clause. For exit from $[a,1-a]$, check the open-set clause for its complement. The closed-set example on the hitting-time page concerns exit from $(a,1-a)$ instead.

## Sources

- ATLAS, [selection-only solution](https://github.com/facebookresearch/atlas-lean/blob/73ff537f8ab365f93c30b205cf1275abb77c3c74/library/Domains/Biology/PopulationGenetics/Diffusion/KimuraFixationProcess.lean#L95-L101) and [selection–mutation solution](https://github.com/facebookresearch/atlas-lean/blob/73ff537f8ab365f93c30b205cf1275abb77c3c74/library/Domains/Biology/PopulationGenetics/Diffusion/SelectionMutationMartingaleProblem.lean#L64-L71), for the interval path and time conventions.
- The mathlib Community, *mathlib4*, [`Filtration.natural`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L427-L440) and [`Martingale`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Martingale/Basic.lean#L45-L53), for the two definitions in the time-interval check, and [`Martingale.integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Martingale/Basic.lean#L94-L97), for integrability.
- The mathlib Community, *mathlib4*, [`ConditionallyCompleteLinearOrder.isCompact_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/IsLUB.lean#L240-L245), for compactness of closed real intervals, and [`ContDiff.continuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L1149-L1151), for continuity of the test function.
- ATLAS, [`KimuraFixationProcess.continuous_generator`](https://github.com/facebookresearch/atlas-lean/blob/73ff537f8ab365f93c30b205cf1275abb77c3c74/library/Domains/Biology/PopulationGenetics/Diffusion/KimuraFixationProcess.lean#L714-L721), for continuity of the selection-only generator applied to a $C^2$ test.

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, <https://doi.org/10.1007/978-1-4612-0949-2>, usual augmentation (Ch. 1, topic level).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, filtrations, Ch. 2 and Ch. 4 (topic level).
