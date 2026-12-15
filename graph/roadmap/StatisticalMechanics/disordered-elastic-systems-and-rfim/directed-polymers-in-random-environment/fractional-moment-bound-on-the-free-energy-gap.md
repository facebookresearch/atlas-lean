# Fractional moment bound on the free-energy gap

A fractional moment of the normalized partition function bounds the gap between the annealed and the quenched free energy from below. Unlike the first moment, which is one by construction, a fractional moment can be estimated after tilting the environment, which is what makes the bound usable.

Let $d \ge 1$ and let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be i.i.d., centred, of unit variance, with $\lambda(\beta') = \log \mathbb{E}[e^{\beta' \omega(1, 0)}] < \infty$ for every $0 \le \beta' \le B$, some $B > 0$. Fix $0 < \beta \le B$ and let

$$
W_N(\beta) = E_0\Bigl[\exp\Bigl(\sum_{i=1}^{N} \bigl[\beta \omega(i, S_i) - \lambda(\beta)\bigr]\Bigr)\Bigr]
$$

be the normalized partition function, where $E_0$ averages over the simple random walk $S$ of length $N$ and $\mathbb{E}$ below averages over the environment. Write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$ for the gap at the quenched free energy, so that $\lim_N N^{-1} \log W_N(\beta) = -\Delta(\beta)$ almost surely.

**Proposition (fractional moment bound).** For every $\theta \in (0, 1)$,

$$
\Delta(\beta) \ \ge\ -\liminf_{N \to \infty} \frac{1}{\theta N} \log \mathbb{E}\bigl[W_N(\beta)^{\theta}\bigr].
$$

In particular, if $\mathbb{E}[W_N(\beta)^{\theta}]$ decays exponentially in $N$ for one $\theta \in (0, 1)$, then $\Delta(\beta) > 0$: very strong disorder holds at that $\beta$.

The bound is Jensen's inequality for the logarithm, applied to $W_N^{\theta}$: $\mathbb{E}\log W_N = \theta^{-1}\,\mathbb{E}\log W_N^{\theta} \le \theta^{-1} \log \mathbb{E}[W_N^{\theta}]$. That step holds for every $\theta > 0$; the restriction $\theta < 1$ is what leaves the bound something to say, since $\mathbb{E}[W_N^{\theta}] \ge 1$ once $\theta \ge 1$.

In the sources the bound is used with two further steps: the partition function is decomposed according to where the trajectory goes, and the law of the environment is then replaced, on each piece, by a tilted law chosen to make a large contribution unlikely while staying close to the original law.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function $Z_N(\beta)$ and its normalization $W_N(\beta)$
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy and the annealed bound $p(\beta) \le \lambda(\beta)$

## Proof depends on

- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy as the limit of $N^{-1}\,\mathbb{E}[\log Z_N]$, so that $N^{-1}\,\mathbb{E}[\log W_N] \to -\Delta(\beta)$

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): §2.1, (2.2)–(2.3), p. 5, and Proposition 1.3, p. 3, for the almost-sure limit of $N^{-1}\log W_N(\beta)$ under the same conditions, numbering as read in [arXiv:0901.0699v3](https://arxiv.org/abs/0901.0699v3), the author's final version accepted for publication; the published edition was not read. The source writes $p(\beta)$ for $-\Delta(\beta)$, the free energy of the normalized partition function.
- Q. Berger and H. Lacoin, "The high-temperature behavior for the directed polymer in dimension $1 + 2$", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53 (2017), 430–450, [doi:10.1214/15-AIHP721](https://doi.org/10.1214/15-AIHP721): §2.1, (2.1)–(2.2), which is the case $\theta = 1/2$ with the environment condition (1.2); numbering as read in [arXiv:1506.09055v1](https://arxiv.org/abs/1506.09055v1); the published edition was not read. The range $\theta \in (0, 1)$ above is Lacoin's.
