# Forward equation for a minimal chain

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$.
Let $p_{ij}(t)=\mathbb P_i(X_t=j)$ for the minimal continuous-time Markov chain $X$ with
rate matrix $Q$. For each $i,j\in I$, the series $\sum_{k\ne j}p_{ik}(t)q_{kj}$ converges
uniformly on $[0,T]$ for every finite $T\ge 0$. The entry $p_{ij}$ is differentiable for
$t>0$ and right differentiable at zero, with

$$
p'_{ij}(t)=\sum_{k\in I}p_{ik}(t)q_{kj}\quad(t\ge 0),
\qquad p_{ij}(0)=\mathbf 1_{\{i=j\}}.
$$

No assumption of non-explosion is needed.

## Depends on

- [Minimal chain](../jump-and-holding-time-construction-for-minimal-ctmcs.md): the transition function restricted to the original state space.
- [Path of the minimal chain](../minimal-ctmcpath.md): the state at a fixed time.

## Proof depends on

- [Last-jump identity](last-jump-identity-for-a-minimal-chain.md): the integral equation for the incoming rates.
- [Minimal backward equation](../minimal-backward-equation-for-countable-ctmcs.md): differentiability and the derivative in terms of the initial state.
- [Weierstrass M-test](../../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): uniform convergence for a summable majorant.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §2.8, Theorems 2.8.3–2.8.4 and 2.8.6, especially the convergence and differentiation argument after (2.7).
