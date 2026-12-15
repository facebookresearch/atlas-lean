# Fractional moment bound on the free-energy gap

A fractional moment of the normalized partition function bounds the gap between the annealed and the quenched free energy from below. Unlike the first moment, which is one by construction, a fractional moment can be estimated after tilting the environment, which is what makes the bound usable.

Let $d \ge 1$, let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be an i.i.d. environment with $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1, 0)}] < \infty$, and let

$$
W_N(\beta) = \mathbb{P}\Bigl[\exp\Bigl(\sum_{i=1}^{N} \bigl[\beta \omega(i, S_i) - \lambda(\beta)\bigr]\Bigr)\Bigr]
$$

be the normalized partition function of the simple random walk $S$ of length $N$. Write $\Delta(\beta) := \lambda(\beta) - p(\beta) \ge 0$ for the gap at the quenched free energy, so that $\lim_N N^{-1} \log W_N(\beta) = -\Delta(\beta)$ almost surely.

**Proposition (fractional moment bound).** For every $\theta \in (0, 1)$,

$$
\Delta(\beta) \ \ge\ -\liminf_{N \to \infty} \frac{1}{\theta N} \log \mathbb{E}\bigl[W_N(\beta)^{\theta}\bigr].
$$

In particular, if $\mathbb{E}[W_N(\beta)^{\theta}]$ decays exponentially in $N$ for one $\theta \in (0, 1)$, then $\Delta(\beta) > 0$: very strong disorder holds at that $\beta$.

The bound is Jensen's inequality applied to the concave map $w \mapsto w^{\theta}$, which is why the exponent must be smaller than one. Its use is always in the same two steps: replace the law of the environment on a block by a tilted law chosen to make a large partition function unlikely while staying close to the original law, then combine the blocks, either through a criterion at one finite scale or through a coarse-graining over corridors.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): the partition function $Z_N(\beta)$ and its normalization $W_N(\beta)$
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the quenched free energy and the annealed bound $p(\beta) \le \lambda(\beta)$

## Proof depends on

- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): the almost sure limit defining the quenched free energy

## Sources

- H. Lacoin, "New bounds for the free energy of directed polymers in dimension $1 + 1$ and $1 + 2$", *Communications in Mathematical Physics* 294 (2010), 471–503, [doi:10.1007/s00220-009-0957-3](https://doi.org/10.1007/s00220-009-0957-3): §2.1, (2.2)–(2.3), p. 5, numbering as read in [arXiv:0901.0699v3](https://arxiv.org/abs/0901.0699v3), the author's final version accepted for publication; the published edition was not read. The source writes $p(\beta)$ for $-\Delta(\beta)$, the free energy of the normalized partition function.
- Q. Berger and H. Lacoin, "The high-temperature behavior for the directed polymer in dimension $1 + 2$", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53 (2017), 430–450, [doi:10.1214/15-AIHP721](https://doi.org/10.1214/15-AIHP721): §2.1, (2.1)–(2.2), numbering as read in [arXiv:1506.09055v1](https://arxiv.org/abs/1506.09055v1); the published edition was not read.
