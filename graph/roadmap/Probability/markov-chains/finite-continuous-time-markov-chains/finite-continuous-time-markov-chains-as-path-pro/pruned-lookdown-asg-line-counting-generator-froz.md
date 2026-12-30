# Generator of the pruned lookdown ancestral selection graph line count

Use the two-type model of the [type of the common ancestor under selection and mutation](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/common-ancestor-type-distribution.md) in the convention of Lenz, Kluth, Baake and Wakolbinger: types $0$ (beneficial) and $1$, the diffusion limit of a Moran model in which type $0$ reproduces at relative rate $1+s_N$, with $Ns_N\to\sigma\ge0$, and mutation to type $j$ at rate $u_N\nu_j$, with $Nu_N\to\theta\ge0$, where $\nu_0,\nu_1\ge0$ and $\nu_0+\nu_1=1$. The frequency $x$ of type $0$ is then a Wright–Fisher diffusion with drift $(1-x)\theta\nu_0-x\theta\nu_1+\sigma x(1-x)$ and diffusion coefficient $2x(1-x)$. In this convention the ancestral selection graph line count jumps from $k$ to $k-1$ at rate $k(k-1)$ and from $k$ to $k+1$ at rate $k\sigma$.

The pruned lookdown ancestral selection graph has its lines at levels $0,1,\ldots,L$; let $L\in\mathbb N_0$ be the level of its top line (so it has $L+1$ lines). Backwards in time, $L$ is a continuous-time Markov chain on $\mathbb N_0$ with the following transition rates: from $n=0$ the only jump is to $1$, at rate $\sigma$; for $n\ge1$,

$$q(n,n+1)=(n+1)\sigma,\qquad q(n,n-1)=n(n+1)+n\theta\nu_1+\theta\nu_0,\qquad q(n,n-\ell)=\theta\nu_0\quad(2\le\ell\le n),$$

and all other off-diagonal rates are zero. Its total exit rate from $n\ge1$ is $n(n+1)+n\theta+(n+1)\sigma$. With the diagonal equal to minus the exit rate, the rate-matrix action on $f:\mathbb N_0\to\mathbb R$ is, for $n\ge1$,

$$(\mathcal G f)(n)=(n+1)\sigma\,[f(n+1)-f(n)]+\bigl(n(n+1)+n\theta\nu_1\bigr)[f(n-1)-f(n)]+\theta\nu_0\sum_{m=0}^{n-1}[f(m)-f(n)],$$

and $(\mathcal G f)(0)=\sigma\,[f(1)-f(0)]$. Each row has finite support, so this expression is pointwise defined; it does not specify the domain of a generator defined by differentiation of a semigroup.

Without mutation ($\theta=0$) the jumps are $n\to n+1$ at rate $(n+1)\sigma$ and $n\to n-1$ at rate $(n+1)n$, so $L+1$ is the ancestral selection graph line count of this convention. Run at half speed, it is the [ancestral selection graph line count](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/realized-asg-line-counting-process-countable-ctm.md) with birth rate $\sigma'k$ and death rate $\binom k2$, where $\sigma'=\sigma/2$.

The cited author manuscript numbers levels from $1$: its top level $L_r$ is also its line count. Here the levels are numbered from $0$, so the top level is $L=L_r-1$. To translate equation (9), subtract one from both the starting and the destination states: its count $k$ is our $n+1$, and its range $2\le\ell<k$ becomes $2\le\ell\le n$. The downward rule only applies when the destination exists. At one line (our $n=0$), no mark can send the count to zero lines, even when $\theta\nu_0>0$.

## Depends on

- [Type of the common ancestor under selection and mutation](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/common-ancestor-type-distribution.md)
- [Generator of the Wright–Fisher diffusion with selection and mutation](../../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md), for the diffusion operator at half speed.
- [Ancestral selection graph of a sample](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/ancestral-selection-graph-of-a-sample.md), for the unpruned event law with coalescence rate $1$ per pair.
- [Generator of the ancestral selection graph line-counting process](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/asg-generator.md), for the mutation-free line-count operator at half speed.

## Proof depends on

- [The ancestral selection graph line count as a non-explosive chain](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/realized-asg-line-counting-process-countable-ctm.md)
- [Minimal continuous-time Markov chain on a countable state space](jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Competing exponential clocks](../../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md), for the first ring time and the winning clock.
- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md), for the generator convention on finite state spaces.
- [Strong lumpability onto the image of a finite Markov chain](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md), for the Markov property of finite-chain projections under generator intertwining.
- [Non-explosion criteria and Kolmogorov equations on a countable state space](non-explosion-criteria-and-kolmogorov-equations.md), for the Lyapunov criterion for non-explosion.

## Expansion

- **Pruned event law.** The joint backward evolution of the occupied levels and the unique immune line under branching, coalescence and both types of mutation.
- **Rates between top levels.** For every $n\ge0$ and $m\ne n$, the total rate into top level $m$ from any configuration with top level $n$ is $q(n,m)$, regardless of the immune line's level.
- **Top-level chain.** The Markov property of $L$ on $\mathbb N_0$ with the displayed stable, conservative rate matrix.
- **Mutation-free law.** For $\theta=0$, equality in law of $L+1$ run at half speed and the unpruned line count with selection parameter $\sigma/2$ and the same initial count.

## Sources

- U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, [*Looking down in the ancestral selection graph: a probabilistic approach to the common ancestor type distribution*](https://doi.org/10.1016/j.tpb.2015.01.005), *Theoretical Population Biology* 103 (2015), 27–37. [Author manuscript, arXiv:1409.0642v2](https://arxiv.org/abs/1409.0642v2). See §2.1 for the model, §2.2, equation (1) and footnote 4 for the original line count and clock convention, §4.2 for the mark rates, and §§5.1–5.2, Fig. 12 and equation (9) for pruning and the resulting transitions.
