# First-step decomposition of path sums of a time-inhomogeneous chain

Let $S$ be a finite set, let $\tau<n$ be integers, and for $\tau\le k<n$ let $p(k)=(p_{jl}(k))_{j,l\in S}$ be a real matrix. For a date $\tau\le t\le n$ and $s\in S$ let $\mathcal X_t^s$ be the set of the paths $x=(x_t,\dots,x_n)$ in $S$ with $x_t=s$, and let

$$
P_t(x)=\prod_{k=t}^{n-1}p_{x_kx_{k+1}}(k)
$$

be the [weight of the path](path-weight.md) without an initial weight. The empty product for $t=n$ is $1$. Let $s\in S$.

1. For every function $G:\mathcal X_\tau^s\to\mathbb R$

    $$
    \sum_{x\in\mathcal X_\tau^s}P_\tau(x)\,G(x)=\sum_{j\in S}p_{sj}(\tau)\sum_{x'\in\mathcal X_{\tau+1}^j}P_{\tau+1}(x')\,G(s,x').
    $$

2. If every row of every $p(k)$ has the sum $1$, then $\sum_{x\in\mathcal X_t^s}P_t(x)=1$ for all $\tau\le t\le n$. If the entries are nonnegative, too, the weights form a probability distribution on $\mathcal X_t^s$, and for $t\le m\le n$ the total weight of the paths with a given beginning $(x_t,\dots,x_m)$ is $\prod_{k=t}^{m-1}p_{x_kx_{k+1}}(k)$. So this is the law of the chain that starts in $s$ at the date $t$ with the transition matrices $p(k)$: if $m<n$ and the beginning $(x_t,\dots,x_m)$ has positive weight, then, given this beginning, the next state $x_{m+1}$ is $l$ with the probability $p_{x_ml}(m)$.
3. Let the rows have the sum $1$, let $\alpha,\beta\in\mathbb R$ and $\gamma:S\to\mathbb R$, and suppose that $G(s,x')=\alpha+\beta\bigl(\gamma_j+G'(x')\bigr)$ for all $j\in S$ and $x'\in\mathcal X_{\tau+1}^j$, with a function $G'$ on the paths from the date $\tau+1$. Then

    $$
    \sum_{x\in\mathcal X_\tau^s}P_\tau(x)\,G(x)=\alpha+\beta\sum_{j\in S}p_{sj}(\tau)\Bigl(\gamma_j+\sum_{x'\in\mathcal X_{\tau+1}^j}P_{\tau+1}(x')\,G'(x')\Bigr).
    $$

Matrix entries may be $0$. The formulas in items 1 and 3 and the total weight in item 2 involve no conditional probabilities, so they need no event of positive probability. Only the last sentence of item 2, on the next state, is about a conditional probability, and it is limited to beginnings of positive weight.

## Depends on

- [Weight of a path of a time-inhomogeneous chain](path-weight.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Sum over a finite Cartesian product](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-prod-type.md)
- [Splitting a product at an interval endpoint](../../../Algebra/big-operators/splitting-a-product-at-an-interval-endpoint/statement.md)
- [Multiplying a finite sum by a constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
- Splitting off the first entry is a bijection from the paths $(x_{\tau+1},\dots,x_n)$ to the pairs of a state $j$ and a path starting at $j$ (`Fin.consEquiv` in Mathlib), and a sum can be reindexed along a bijection (`Equiv.sum_comp` in Mathlib)

## Related results

- [Backward vector of a time-inhomogeneous chain](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/backward-vec.md), for functions of the last state only

## Expansion

Compare the decomposition with a textbook account of the Markov property at the first step and give the place.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.1.1 (not read; unverified): background, for the probability of a path as a product of transition probabilities.
- The three items and their proofs are derived here.
