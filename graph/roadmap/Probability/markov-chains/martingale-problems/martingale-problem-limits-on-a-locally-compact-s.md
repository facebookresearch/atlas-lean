# Martingale-problem limits on a locally compact state space

Let $E$ be a locally compact Polish space, $T>0$, and $\mathcal G$ a countable set of pairs $(f,Af)$ with $f\in C_c(E)$ and $Af$ bounded continuous, such that every pair of the graph of $A$ is the bounded-pointwise limit of a sequence in $\mathcal G$ ([countable core lemma](countable-bounded-pointwise-graph-core-for-marti.md)). Let $X^N$ be càdlàg processes in $E$ and $A_N$ operators such that:

1. for every $(f,Af)\in\mathcal G$, $f(X^N_t)-f(X^N_0)-\int_0^tA_Nf(X^N_s)\,ds$ is a martingale with respect to the natural filtration of $X^N$;
2. for every $(f,Af)\in\mathcal G$, $\sup_N\sup_{x\in E}|A_Nf(x)|<\infty$ and $\sup_{x\in K}|A_Nf(x)-Af(x)|\to0$ for every compact $K\subseteq E$;
3. $X^N_0\Rightarrow\mu$;
4. the laws of $X^N$ are C-tight in $D([0,T],E)$ and satisfy compact containment: for every $\eta>0$ there is a compact $K$ with $\inf_N\mathbb P(X^N_t\in K\text{ for all }t\le T)\ge1-\eta$ (as in the [Aldous criterion with compact containment](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)).

Then every subsequential limit in law $X$ has continuous paths and solves the $(A,\mu)$ [martingale problem](martingale-problems-generic-definition.md) on $[0,T]$ for the pairs of $\mathcal G$, hence, by the countable core lemma, for the whole graph of $A$.

## Depends on

- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)
- [Aldous tightness criterion in D([0,T],E) with initial and compact-containment conditions](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)
- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [A countable bounded-pointwise core of the graph suffices for a martingale problem](countable-bounded-pointwise-graph-core-for-marti.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [C-tightness: tight laws with vanishing maximal jumps have continuous limit points](../../convergence-of-measures/skorokhod-space/c-tightness-criterion.md)
- [Continuous mapping theorem](../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Related topics

- [Limits of rescaled Markov chains solve the limit martingale problem](existence-by-approximation-limits-of-chains-solv.md): Markov chains on a compact space.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4.
