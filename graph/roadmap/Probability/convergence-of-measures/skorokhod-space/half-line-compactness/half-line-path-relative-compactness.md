# Relative compactness of path families on the half-line

Let $(E,r)$ be a complete metric space and $A\subseteq D_E[0,\infty)$. The closure of $A$ in the local $J_1$ topology is compact if and only if both conditions hold:

1. For every rational $t\ge0$, there is a compact $\Gamma_t\subseteq E$ such that $x(t)\in\Gamma_t$ for every $x\in A$.
2. For every $S>0$,

    $$
    \lim_{\delta\downarrow0}\sup_{x\in A} w'_{\rm EK}(x,\delta,S)=0.
    $$

The supremum here is of nonnegative oscillations, with value zero for an empty family. The criterion is for the half-line modulus, not the [endpoint-aware modulus](../endpoint-aware-modulus-w-t-of-finite-valued-cadl.md), whose last interval is closed at a prescribed terminal time.

## Depends on

- [Skorokhod J1 metric on the half-line](local-j1-metric.md)
- [Ethier–Kurtz half-line oscillation modulus](half-line-oscillation-modulus.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Completeness and separability of half-line Skorokhod space](local-j1-polish.md)
- [Compact closure of step paths with uniformly separated jumps](half-line-separated-step-compactness.md)
- [Regularity of the half-line oscillation modulus](half-line-modulus-regularity.md)

## Expansion

Link the compact containment of the values of a compact path family (Remark 6.4 and Problem 16), and the approximation in the half-line metric by the separated step classes with coefficients sampled at rational times.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986; 2005 reprint), Chapter 3, Theorem 6.3, (6.7), and proof, pp. 123–124.
