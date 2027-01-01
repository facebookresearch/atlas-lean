# Semigroup convergence implies finite-dimensional convergence

Let $E$ be a compact metric space and $(T(t))_{t\ge0}$ a Feller semigroup on $C(E)$, with transition kernels $(K_t)$. For each $N$ let $(X^N_k)_{k\ge0}$ be a discrete-time Markov chain on $E$ with transition operator $T_Nf(x)=\mathbb E\bigl[f(X^N_{k+1})\mid X^N_k=x\bigr]$, and let $a_N\to\infty$. Assume that

- $T_N^{\lfloor a_Nt\rfloor}f\to T(t)f$ uniformly on $E$, locally uniformly in $t\ge0$, for every $f\in C(E)$;
- $X^N_0\to\mu$ in law.

Then for all $0\le t_1<\dots<t_k$ the law of $\bigl(X^N_{\lfloor a_Nt_1\rfloor},\dots,X^N_{\lfloor a_Nt_k\rfloor}\bigr)$ converges weakly to that of $(X_{t_1},\dots,X_{t_k})$, where $X$ is the Markov process with semigroup $(T(t))$ and initial law $\mu$, whose finite-dimensional laws are those of the [path-space measure](path-measure.md) integrated against $\mu$.

## Depends on

- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Feller semigroups on $C(E)$](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Markov kernel of a positive unital operator](markov-kernel-of-positive-operator.md)
- [Markov chain with respect to a filtration](../chapman-kolmogorov-equations/is-markov-chain.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Weak topology and Borel σ-algebra on probability measures](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Path-space measure of a Markov semigroup](path-measure.md)
- [Markov path measure with a prescribed initial law](path-measure-with-an-initial-law.md)

## Proof depends on

- [Markov kernels are determined by integrals of continuous functions](kernel-ext-of-forall-integral-continuous.md)
- [Identity operator kernel is pointwise Dirac](markov-kernel-of-positive-operator-id-ap.md)
- [Operator composition corresponds to kernel composition](markov-kernel-of-positive-operator-comp.md)
- [Kernel of a positive operator represents it on continuous functions](integral-markov-kernel-of-positive-opera.md)
- [Ordered finite projections of the Markov path measure](map-ordered-path-measure.md)
- [Appending one time to a finite chain law](map-init-last-finite-chain-law-snoc.md)
- [Markov property for bounded functions after any number of steps](../chapman-kolmogorov-equations/cond-exp-comp-eq-integral-pow.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Integrals of conditional expectations over past events](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Change of variables for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Uniform convergence as convergence of the supremum errors](../../../Analysis/sequences-and-series/convergence/uniform-convergence/uniform-norm-convergence/tendsto-uniformly-on-iff-tendsto-sup-nor.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Compactness of products](../../../Topology/compactness/tychonoff-theorem.md)
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)
- [Stone–Weierstrass: point-separating subalgebras are dense](../../../Topology/function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Portmanteau: weak convergence from lower bounds on open sets](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-converse-from-open-sets.md)

## Related results

- [Trotter-Kurtz: chain semigroups converge to a limit semigroup](trotter-kurtz-chain-semigroups-converge-to-a-lim.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Chapter 4 (convergence of finite-dimensional distributions).
