# C-tightness: tight laws with vanishing maximal jumps have continuous limit points

Let $(E,r)$ be a metric space and $T>0$. Give the
[Skorokhod space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
$D([0,T],E)$ of càdlàg paths the J1 topology and its Borel $\sigma$-algebra.
For $x\in D([0,T],E)$ and $0<t\le T$, write $x(t-)$ for the left limit of $x$
at $t$. Its maximal jump, including any jump at $T$, is

$$J(x)=\sup_{0<t\le T}r\bigl(x(t),x(t-)\bigr).$$

Let $X^n$ be random elements of $D([0,T],E)$ with laws $\mu_n$, $n\ge 1$.
The laws are called **C-tight** if they are tight and every weak subsequential
limit gives probability one to the set $C([0,T],E)$ of continuous paths.

Suppose the laws are tight and $J(X^n)\to 0$ in probability, that is,
$\mu_n(\{x:J(x)>\eta\})\to 0$ for every $\eta>0$. Then the laws are C-tight:
for every subsequence $(\mu_{n_j})$ converging weakly to a probability measure
$\mu$ on $D([0,T],E)$,

$$\mu\bigl(C([0,T],E)\bigr)=1.$$

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Tight family of probability measures](../tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md)
- [Càdlàg functions tend to their strict left limits](cadlag-strict-left-limit.md)
- [Portmanteau: lower bound on open sets](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-lower-bound-on-open-sets.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 3, Section 13.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 3, Section 10.
