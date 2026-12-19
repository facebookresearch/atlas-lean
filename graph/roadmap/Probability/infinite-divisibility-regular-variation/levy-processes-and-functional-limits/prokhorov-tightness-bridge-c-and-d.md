# Weak convergence in $C([0,1])$ and $D([0,1])$ via Prokhorov tightness

A sequence of processes in $C([0,1])$ or Skorokhod space $D([0,1])$ converges weakly if and only if its laws are tight (controlled by the uniform or $w'$ modulus) and its finite-dimensional distributions converge on a dense subset containing $1$.

Let $(X^{(n)})_{n \ge 1}$ and $X$ be random elements of a path space $S$, where either $S = C([0, 1], \mathbb{R})$ with the uniform metric or $S = D([0, 1], \mathbb{R})$ with the Skorokhod $J_1$ metric. Let $T_X = \{0, 1\} \cup \{t \in (0, 1) : \mathbb{P}(X_t = X_{t-}) = 1\}$, the set of $t$ at which the projection $x \mapsto x(t)$ is continuous almost surely under the law of $X$ (so $T_X = [0, 1]$ when $S = C([0, 1])$, and $[0, 1] \setminus T_X$ is at most countable in $D([0, 1])$). Then $X^{(n)} \xrightarrow{d} X$ in $S$ if and only if:

1. **Finite-dimensional convergence:** for every finite tuple $t_1, \dots, t_k \in T_X$ (equivalently, on a dense subset $D_0 \subset T_X$ containing $1$), the finite-dimensional vector $(X_{t_1}^{(n)}, \dots, X_{t_k}^{(n)})$ converges in law to $(X_{t_1}, \dots, X_{t_k})$ in $\mathbb{R}^k$;

2. **Tightness:** the family of laws $\{\mathcal{L}(X^{(n)})\}_{n \ge 1}$ is tight in $S$, which holds by Arzelà–Ascoli in $C([0, 1])$ (control of $|X_0^{(n)}|$ and the uniform modulus of continuity) and by Billingsley's modulus $w'$ or Aldous's stopping-time criterion in $D([0, 1])$.

Because both $C([0, 1])$ and $D([0, 1])$ are Polish spaces, Prokhorov's theorem turns tightness into relative compactness, and finite-dimensional convergence identifies the unique subsequential limit.

## Depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Tightness in $C(\[0,1\])$ from a modulus-of-continuity bound](../../convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-tight-measure-set-of-modulus.md)
- [The $J_1$ metric on real càdlàg paths](../../convergence-of-measures/skorokhod-space/j1-metric-on-real-cadlag-paths.md)
- [Tightness in $D(\[0,T\],E)$ from compact containment and the modulus $w'$](../../convergence-of-measures/skorokhod-space/tightness-in-d-via-the-modulus-w-prime.md)
- [Aldous tightness criterion in D(\[0,T\],E) with initial and compact-containment conditions](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Tightness in $C(\[0,1\])$ from a modulus-of-continuity bound](../../convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-tight-measure-set-of-modulus.md)
- [The Skorokhod space is Polish for a Polish state space](../../convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [Finite-dimensional distributions determine laws on Skorokhod space](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)
- [Tightness in $D(\[0,T\],E)$ from compact containment and the modulus $w'$](../../convergence-of-measures/skorokhod-space/tightness-in-d-via-the-modulus-w-prime.md)
- [Aldous tightness criterion in D(\[0,T\],E) with initial and compact-containment conditions](../../convergence-of-measures/skorokhod-space/aldous-tightness-criterion-in-d-0-t-e-with-initi.md)

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley Series in Probability and Statistics, Wiley (1999), [Wiley](https://doi.org/10.1002/9780470316962), Chapter 2, Theorem 7.1 and Theorem 7.5 (for $C[0,1]$) and Chapter 3, Theorem 13.1 and Theorem 13.2 (for $D[0,1]$).
- J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed., Grundlehren der mathematischen Wissenschaften 288, Springer (2003), [Springer](https://link.springer.com/book/10.1007/978-3-662-05265-5), Chapter VI, Section 3, Theorem 3.21.
