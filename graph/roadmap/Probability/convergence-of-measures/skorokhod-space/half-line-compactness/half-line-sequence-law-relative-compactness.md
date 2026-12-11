# Relative compactness of a sequence of half-line Skorokhod laws

Let $(E,r)$ be complete and separable, and let $(X_m)_{m\ge1}$ be a sequence of processes with paths in $D_E[0,\infty)$. Their path laws have compact closure in the weak topology on local $J_1$ Borel probability measures if and only if:

1. For every $\eta>0$ and rational $t\ge0$, some compact $\Gamma_{\eta,t}\subseteq E$ satisfies

    $$
    \liminf_{m\to\infty}\mathbb P\bigl(X_m(t)\in\Gamma_{\eta,t}^{\eta}\bigr)\ge1-\eta,
    $$

    where $\Gamma^{\eta}=\{x\in E:\inf_{y\in\Gamma}r(x,y)<\eta\}$ is the open $\eta$-neighbourhood of a set $\Gamma\subseteq E$.

2. For every $\eta>0$ and $S>0$, some $\delta>0$ satisfies

    $$
    \limsup_{m\to\infty}\mathbb P\bigl(w'_{\rm EK}(X_m,\delta,S)\ge\eta\bigr)\le\eta.
    $$

## Depends on

- [Skorokhod J1 metric on the half-line](local-j1-metric.md)
- [Ethier–Kurtz half-line oscillation modulus](half-line-oscillation-modulus.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Weak topology on probability measures](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md) (the topology in its opening definition)

## Proof depends on

- [Relative compactness of families of laws on half-line Skorokhod space](half-line-family-law-relative-compactness.md)
- [Regularity of the half-line oscillation modulus](half-line-modulus-regularity.md)

## Expansion

Link tightness of the individual coordinate laws and the finite-initial-segment reduction from the sequence conditions to the uniform family conditions.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986; 2005 reprint), Chapter 3, Corollary 7.4, (7.13)–(7.14), pp. 129–130; §1, (1.2), for the notation $\Gamma^{\eta}$.
