# Hitting probabilities of finite birth–death chains

Let $N\ge1$ be an integer and let $X=(X_t)_{t\ge0}$ be a continuous-time
Markov chain on $\{0,\ldots,N\}$ with rate matrix $Q$ and jumps only
between neighbors. At each interior state $1\le j<N$ the birth and death
rates $\lambda_j=Q(j,j+1)$ and $\mu_j=Q(j,j-1)$ are positive and finite.
Write $\mathbb P_i$ for the law starting at $i$. For $a\in\{0,N\}$ set
$\tau_a=\inf\{t\ge0:X_t=a\}$, with $\inf\varnothing=\infty$. A start at
an endpoint counts as an immediate hit, and neither endpoint needs to be
absorbing.

Set $\rho_0=1$ and $\rho_k=\prod_{j=1}^k\frac{\mu_j}{\lambda_j}$ for
$1\le k<N$. Then

$$\mathbb P_i(\tau_0<\tau_N)
 =\frac{\sum_{k=i}^{N-1}\rho_k}{\sum_{k=0}^{N-1}\rho_k},
 \qquad 0\le i\le N.$$

The probability is $1$ at $i=0$ and $0$ at $i=N$ (empty numerator).
These are the only cases when $N=1$. With equal birth and death rates
the answer is $(N-i)/N$. If the ratio $\lambda_j/\mu_j=r>0$ is
constant, the complementary fixation probability $\mathbb P_i(\tau_N<\tau_0)$ is
$(1-r^{-i})/(1-r^{-N})$ when $r\ne1$, and $i/N$ when $r=1$.
This is the ratio check for a correspondingly normalized Moran model,
not an assumption about the model's absolute clock.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Law of the driving step sequence](../finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Finite continuous-time path](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Hitting time of a continuous-time Markov chain](ctmc-hitting-time.md)
- [Ratio products of a birth–death chain](../../birth-death-processes/rho.md)

## Proof depends on

- [Jump chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-chain.md)
- [Jump matrix of a rate matrix](../finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Law of a finite jump path](../the-law-of-the-jump-chain-of-a-finite-continuous/ctmc-jump-path.md)
- [Exponential clocks of the step sequence](../finite-continuous-time-markov-chains-as-path-pro/ctmc-map-clock-infinite-pi.md)
- [Holding times](../finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Path value between consecutive jump times](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [Stochasticity of the discrete birth–death matrix](../../birth-death-processes/of-prob-mem-row-stochastic.md)
- [Reachability of the top state from every positive state](../../birth-death-processes/exists-pow-apply-pos-last.md)
- [Geometric tail of the absorption time](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/geometric-tail-of-the-absorption-time.md)
- [Dirichlet equation for absorption probabilities](../../stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/dirichlet-equation-for-absorption-probabilities.md)
- [First-step equations for discrete fixation probabilities](../../birth-death-processes/fixation-prob-eq-first-step.md)
- [Closed form of the discrete fixation probability](../../birth-death-processes/fixation-prob-eq-scale-div.md)

## Expansion

The first endpoint visited by $X$ agrees almost surely with the first
endpoint visited by its jump chain, including a visit at step zero.

## Related topics

- [Stationary law of a finite birth–death chain](../../birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th edition (2019), <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>, Example 5.3.9 and Theorem 5.3.10, for the discrete exit-probability recursion. The continuous-time jump-chain translation and boundary convention are explicit above.
