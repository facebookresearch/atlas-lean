# Expected occupation time from pre-hit visit counts

Let $X$ be a finite-state [continuous-time Markov chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with rate matrix $Q$, started at $k$. For a target set $A$ let $\tau=H_A$ be its [first hitting time](ctmc-hitting-time.md), with $\mathbb E_k\tau<\infty$. Let $i$ have exit rate $q_i=-Q_{ii}>0$. A pre-hit visit to $i$ is an arrival in $i$ at a time strictly less than $\tau$, counting time zero if $X_0=i$ and $\tau>0$. Write $V_i$ for the number of such visits. Then

$$\mathbb E_k\int_0^\tau \mathbf 1_{\{X_s=i\}}\,ds=\frac{\mathbb E_k V_i}{q_i}.$$

In particular $\mathbb E_k V_i\leq q_i\mathbb E_k\tau<\infty$. For $i\in A$, both sides are zero.

## Depends on

- [Path of a continuous-time Markov chain](../finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Hitting time of a continuous-time Markov chain](ctmc-hitting-time.md)

## Proof depends on

- [Non-explosion](../finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Jump-and-holding-time construction of a minimal CTMC](../finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)

## Proof

Let $J_0=0$ and $J_n$ be the successive actual jump times, with $J_n=\infty$ if that jump never occurs. Use $Y_n=X_{J_n}$ when $J_n<\infty$. The event $C_n=\{J_n<\tau,\ Y_n=i\}$ is determined by the states up to arrival and the holding times already completed: on $J_n<\infty$, being strictly before the first hit means that none of the states through $Y_n$ is in $A$. On $C_n$ the entire residence interval $[J_n,J_{n+1})$ is before the hit, with $J_{n+1}=\tau$ allowed. By non-explosion these residence intervals account for all time spent in $i$ strictly before $\tau$.

Define the contribution of visit $n$ to be $J_{n+1}-J_n$ on $C_n$ and zero elsewhere; this convention does not multiply an infinite holding time by zero. Given the arrival history on $C_n$, the next holding time is exponential of rate $q_i$, hence has mean $1/q_i$. The expected contribution is $\mathbb P_k(C_n)/q_i$. Tonelli's theorem sums the nonnegative contributions, giving the formula since $V_i=\sum_{n\geq0}\mathbf 1_{C_n}$. The occupation time is at most $\tau$, which proves the finiteness assertion. If $i\in A$, there is no pre-hit arrival or occupation there.

## Sources

- R. Feres, [*Notes for Math 450: Continuoustime Markov chains and Stochastic Simulation*](https://www.math.wustl.edu/~feres/Math450Lect05.pdf), §§3–5, pp. 4–7, for the jump times, hold-and-jump representation, and conditional holding-time law. The occupation formula is obtained by summing the conditional means.
