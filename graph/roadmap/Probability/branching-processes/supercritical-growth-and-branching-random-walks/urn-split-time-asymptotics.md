# Logarithmic asymptotics of urn split times

In the [urn branching process with a split counter](urn-branching-process.md), suppose the [mean addition matrix](generalized-polya-urn.md) $A$ is irreducible with Perron root $\lambda_1>0$. Write $Z(t)=(X(t),N(t))$ and let $b$ be the last coordinate vector in $\mathbb R^{d+1}$. The time of split number $n$ is $\tau_n=\min\{t\ge 0:b^{\mathsf T}Z(t)\ge n\}$ for $n\ge 1$.

Write $W$ for the positive almost sure limit factor in $e^{-\lambda_1 t}Z(t)\to Ww$, where $w=(v,\lambda_1^{-1})$ and $v$ is the positive left Perron vector of $A$ normalized to sum to one, written as a column. Then

$$
\tau_n-\frac{\log n}{\lambda_1}
\longrightarrow -\frac{\log W+\log(b^{\mathsf T}w)}{\lambda_1}
\quad\text{almost surely as } n\to\infty.
$$

## Depends on

- [Generalized Pólya urn with random additions](generalized-polya-urn.md)
- [Urn branching process with a split counter](urn-branching-process.md)

## Proof depends on

- [Athreya–Karlin embedding at successive splits](urn-at-split-times.md)
- [Perron growth of the urn population and its split count](urn-perron-growth.md)

## Sources

- S. Janson, [*Functional limit theorems for multitype branching processes and generalized Pólya urns*](https://www2.math.uu.se/~svantejs/papers/sj154_2.pdf), Stochastic Processes and their Applications 110 (2004), 177–245, author's revision of 11 November 2003, §11, Lemma 11.1, pp. 57–58, with the augmented process, vector $b$ and threshold $n$ of the proof of Theorem 3.21, pp. 60–61, (11.7).
