# Universal joint law of record ages for continuous symmetric random walks

For any continuous symmetric i.i.d. random walk of $n$ steps, the joint distribution of the record count and all $m$ record ages factorizes into universal Sparre Andersen first-passage and survival weights.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with a continuous symmetric distribution, and let $M_n$ and $(\ell_1, \dots, \ell_{M_n})$ be the record count and record ages of $S_0 = 0, S_1, \dots, S_n$. Set $q_k = \binom{2k}{k} 4^{-k}$ for $k \ge 0$ and $f_k = q_{k-1} - q_k = \frac{1}{2k - 1}\binom{2k}{k} 4^{-k}$ for $k \ge 1$. Then for every $n \ge 0$, every $m \in \{1, \dots, n + 1\}$, and all integers $k_1, \dots, k_{m-1} \ge 1$ and $k_m \ge 0$ with $k_1 + \dots + k_m = n$,

$$
\mathbb{P}(M_n = m,\ \ell_1 = k_1, \dots, \ell_{m-1} = k_{m-1},\ \ell_m = k_m) = q_{k_m} \prod_{j=1}^{m-1} f_{k_j},
$$

with the empty product equal to $1$ when $m = 1$.

Equivalently, the sequence of record times forms a renewal process whose inter-arrival distribution is the universal heavy-tailed law $(f_k)_{k \ge 1}$ with $f_k \sim (4\pi)^{-1/2} k^{-3/2}$, completely independent of the underlying step distribution.

## Depends on

- [Record values, record times, and record ages of a random walk](record-times-and-record-ages-of-random-walks.md)
- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)

## Proof depends on

- [Record values, record times, and record ages of a random walk](record-times-and-record-ages-of-random-walks.md)
- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)
- [Strong Markov property for i.i.d. sequences: the post-stopping-time sequence is i.i.d](../../../strong-markov-property-of-i-i-d-sequences/strong-markov-iid-post-stopping-time-seq.md)

## Sources

- S. N. Majumdar and R. M. Ziff, *Universal record statistics of random walks and Lévy flights*, Phys. Rev. Lett. 101 (2008), 050601, Equation (4), [APS](https://doi.org/10.1103/PhysRevLett.101.050601).
- C. Godrèche, S. N. Majumdar, and G. Schehr, *Record statistics of a strongly correlated time series: random walks and Lévy flights*, J. Phys. A: Math. Theor. 50 (2017), 333001, Section 3.2, [IOP](https://doi.org/10.1088/1751-8121/aa71c1).
