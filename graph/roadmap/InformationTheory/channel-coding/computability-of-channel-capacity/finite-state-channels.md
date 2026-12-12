# Capacity of a finite-state channel

A *finite-state channel* with input, output and state alphabets $\mathcal{X}$, $\mathcal{Y}$, $\mathcal{S}$ is given by an initial state $s_0 \in \mathcal{S}$ and, for each input $x$ and current state $s'$, a discrete probability mass function $p(y, s \mid x, s')$ of the output $y$ and the next state $s$, possibly on infinite alphabets. The name refers to a finite state set $\mathcal{S}$, as in both sources; the definition below allows any alphabets. The channel is in *product form* if $p(y, s \mid x, s') = p(y \mid x, s')\, q(s \mid x, s')$. Over $n$ uses from a state $s'$ the channel acts by the joint probability mass function of the output word and the final state, the point mass at the empty word and $s'$ for $n = 0$ and

$$
p^n(y^n, s_n \mid x^n, s') = \sum_{s_{n-1}} p(y_n, s_n \mid x_n, s_{n-1})\, p^{n-1}(y^{n-1}, s_{n-1} \mid x^{n-1}, s'), \qquad p^n(y^n \mid x^n, s') = \sum_{s_n} p^n(y^n, s_n \mid x^n, s').
$$

A code of block length $n$ with $M \ge 1$ messages consists of an encoder sending a message and the initial state to a codeword in $\mathcal{X}^n$ and a decoder sending an output word and the initial state to a message; its average error probability from $s_0$ is the mean over the $M$ messages $m$ of the probability, under $p^n(\cdot \mid \text{codeword of } m, s_0)$, that the decoder does not return $m$, and its rate is $\frac{1}{n} \log_2 M$ ($0$ for $n = 0$). A rate $R > 0$ is *achievable* if for every $\tau > 0$ there is, for every block length $n$, a code whose number of messages $M = M_n \ge 1$ may depend on $n$, such that, for all sufficiently large $n$, $n > 0$ and the rate exceeds $R - \tau$, and the average error probability from $s_0$ tends to $0$ as $n \to \infty$. The *capacity* $C$ of the channel is the supremum, in $[0, \infty]$ and in bits per channel use, of the achievable rates, and $0$ if there is none.

## Remarks

The source's claims beyond the statement above. Both sources take finite alphabets. For a random input $X^n$ on $\mathcal{X}^n$, let $Y^n$ be the output of $n$ uses of the channel from $s_0$, let $I(X^n; Y^n)$ be their [mutual information](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) in bits, let $C_n = \sup_{X^n} \frac{1}{n} I(X^n; Y^n)$, the supremum over all distributions of $X^n$, and let $i(x^n; y^n) = \log_2 \frac{p^n(y^n \mid x^n, s_0)}{p(y^n)}$ be the information density, where $p(y^n)$ is the output distribution. The channel is *information stable* if for every $\gamma > 0$ there is one input process $(X_i)_{i \ge 1}$ such that, with $X^n = (X_1, \ldots, X_n)$,

$$
\lim_{n \to \infty} \Pr\Bigl[\Bigl|\frac{i(X^n; Y^n)}{n C_n} - 1\Bigr| > \gamma\Bigr] = 0 .
$$

The ratio is defined only when $C_n > 0$, and Elkouss and Pérez-García state no convention for $C_n = 0$; this criterion is stated here for channels with $C_n > 0$ for all sufficiently large $n$, the limit being taken over those $n$.

In general the capacity is given by the formula of Verdú and Han; for an information stable channel $W$ it is the mutual information rate $C(W) = \limsup_{n \to \infty} C_n$ (Elkouss and Pérez-García, Supplementary Note 2, eq. (24)). For an *indecomposable* channel, in which the effect of the initial state vanishes, the lower and upper capacities $\lim_n \frac{1}{n} \max_{X^n} \min_{s_0} I(X^n; Y^n \mid s_0)$ and $\lim_n \frac{1}{n} \max_{X^n} \max_{s_0} I(X^n; Y^n \mid s_0)$, with [conditional mutual information](../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md), both equal the capacity (Boche, Schaefer and Poor, Section 3.3, after eq. (10)).

## Sources

- H. Boche, R. F. Schaefer and H. V. Poor, "Shannon meets Turing: non-computability and non-approximability of the finite state channel capacity", Communications in Information and Systems 20 (2020), no. 2, 81–116, https://doi.org/10.4310/CIS.2020.v20.n2.a1; read in arXiv:2008.13270v2 (Section 3, the definitions of codes, achievable rates, capacity and indecomposable channels, of arXiv:2008.13270v2).
- D. Elkouss and D. Pérez-García, "Memory effects can make the transmission capability of a communication channel uncomputable", Nature Communications 9 (2018), article 1149, https://doi.org/10.1038/s41467-018-03428-0; read in arXiv:1601.06101v3 (the section "Notation and main statements", and Supplementary Note 2 with eqs. (19) to (24) for information stability and the capacity of information stable channels, of arXiv:1601.06101v3).
