# Holenstein's conditioning lemma

Given $T=t$, let $U_1,\ldots,U_k$ be independent,
with arbitrary side information $V$. Condition on an event $W$ of positive probability $w$.
Sum over $j$ the statistical distance between the conditional triple $(T,U_j,V)$ and the law
obtained by drawing $(T,V)$ conditionally and sampling $U_j$ afresh given $T$. This is at most
$\sqrt{k}\sqrt{\log_2|V^*|+\log_2(1/w)}$, where $V^*$ is the conditional support.
For a product marginal without side information, $w$ is at most $2^{-\sum_j\delta_j^2}$,
where $\delta_j$ compares the conditional and original $j$th marginal.

## Sources

- T. Holenstein, [*Parallel Repetition: Simplifications and the No-Signaling Case*](https://theoryofcomputing.org/articles/v005a008/), Theory of Computing 5 (2009), equation (2.2), Lemmas 4.1–4.2 and Corollary 4.3.
