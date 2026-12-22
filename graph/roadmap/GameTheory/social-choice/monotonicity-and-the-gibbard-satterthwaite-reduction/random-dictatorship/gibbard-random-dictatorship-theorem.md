# Gibbard's random dictatorship theorem

Let $A$ be a finite set of alternatives with $\lvert A\rvert\ge 3$, let $N=\{1,\dots,n\}$ with $n\ge 1$, and let $d\colon\mathcal{L}(A)^N\to\Delta(A)$ be a decision scheme on profiles of rankings. Then $d$ is strategy-proof in the stochastic dominance sense and ex post efficient if and only if it is a random dictatorship: there are weights $\lambda_1,\dots,\lambda_n\ge 0$ with $\sum_i\lambda_i=1$ such that, for every profile $P$ and every $a\in A$,

$$d(P)(a)=\sum_{i\in N:\ t(P_i)=a}\lambda_i,$$

where $t(P_i)$ denotes the top alternative of $P_i$.

## Remarks

The source's claims beyond the statement above. The *only if* direction is Corollary 1 of Gibbard (1977, Section 5, pp. 677–678), which Gibbard attributes to Sonnenschein. With at least three alternatives, it writes any scheme that is both strategy-proof and Pareto optimific ex post as a weighted average, with nonnegative weights summing to one, of dictatorial schemes; by Definition 11 (p. 677), voter $k$ is a dictator for $d$ when $x\,P_k\,y$ always forces $d(y,P)=0$. The proof of the corollary rests on the weak form of the main theorem of Section 4 (p. 671), by which every strategy-proof scheme is such a weighted average of schemes that are each either *unilateral* (Definition 1: the lottery depends on the ranking of a single voter) or *duple* (Definition 2: two fixed alternatives $x$ and $y$ carry all the probability at every profile, so $d(z,P)=0$ for every other $z$).

## Expansion

1. Show that stochastic dominance strategy-proofness coincides with Gibbard's strategy-proofness: for lotteries $p,q$ and a ranking $P_i$, $p$ gives at least as much probability as $q$ to every upper set $U(a,P_i)$ iff $\sum_a U(a)p(a)\ge\sum_a U(a)q(a)$ for every utility scale $U$ that fits $P_i$ (summation by parts over the ranking).
2. Check that every random dictatorship is strategy-proof and ex post efficient: each dictator component puts all mass on the reporter's top alternative, which is never unanimously dominated, and an agent's report affects only the mass $\lambda_i$, which truthful reporting places on that agent's best alternative.
3. Apply the weak version of Gibbard's theorem: write $d=\sum_t\alpha_t d_t$ with $\alpha_t>0$, $\sum_t\alpha_t=1$, and each $d_t$ a unilateral or duple decision scheme.
4. No $d_t$ is duple: if $d_t$ were duple with pair $\{x,y\}$, pick $z\notin\{x,y\}$ (using $\lvert A\rvert\ge 3$) and a profile in which every agent ranks $z$ above $x$ and $y$; ex post efficiency of $d$ forces $d(x,P)=d(y,P)=0$, hence $d_t(x,P)=d_t(y,P)=0$, so the lottery $d_t(P)$, supported on $\{x,y\}$, has total mass $0$, a contradiction.
5. Each unilateral $d_t$, on the part of agent $k$, is dictatorial with dictator $k$: if $x\,P_k\,y$, take a profile $P'$ with $P'_k=P_k$ and $x\,P'_i\,y$ for every $i$; then $d(y,P')=0$, so $d_t(y,P')=0$, and $d_t(y,P)=d_t(y,P')=0$ because $d_t$ depends only on agent $k$'s ranking.
6. A dictatorial decision scheme with dictator $k$ puts probability $1$ on $t(P_k)$; summing the weights $\alpha_t$ of the components with dictator $k$ gives $\lambda_k$.

## Depends on

- [Random decision scheme and SD strategy-proofness](random-decision-scheme-and-sd-strategy-proofness.md)

## Sources

- [Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, *Econometrica* 45(3):665–681, 1977](https://doi.org/10.2307/1911681), Section 4: Definitions 1–3 and the weak version of the theorem (p. 671); Section 5: Definitions 11 and 12 and Corollary 1 with its proof (pp. 677–678).
