# Almost sure entrance into a set and reachability

Let $Q$ be a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a finite set $S$ and let $R\subseteq S$ be nonempty, with [hitting time](ctmc-hitting-time.md) $H_R$. Then $\mathbb P_y(H_R<\infty)=1$ for every $y\in S$ if and only if $R$ is [reachable](../rate-matrices-of-finite-continuous-time-markov-c/invertible-blocks-and-reachability.md) from every $y\in S$ along positive entries of $Q$.

Moreover $\mathbb P_y(H_R<\infty)=0$ for every $y$ from which $R$ is not reachable.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Hitting time of a continuous-time Markov chain](ctmc-hitting-time.md)
- [Invertible blocks of a rate matrix and reachability](../rate-matrices-of-finite-continuous-time-markov-c/invertible-blocks-and-reachability.md), for the word reachable

## Proof depends on

- [First-step equation for the entrance location](first-step-equation-for-the-entrance-location.md)
- [Invertible blocks of a rate matrix and reachability](../rate-matrices-of-finite-continuous-time-markov-c/invertible-blocks-and-reachability.md), item 3
- [Rate matrix annihilates the constant vector](../rate-matrices-of-finite-continuous-time-markov-c/mul-vec-one.md)
- [Jump matrix of a rate matrix](../finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md) and [non-explosion](../finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md), for the states from which $R$ is not reachable

## Expansion

Compare the criterion with the hitting probabilities in the cited section.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics 2, Cambridge University Press, 1997, Section 3.3: background, for hitting probabilities and mean hitting times.
- The statement in this form and its proof are derived here.
