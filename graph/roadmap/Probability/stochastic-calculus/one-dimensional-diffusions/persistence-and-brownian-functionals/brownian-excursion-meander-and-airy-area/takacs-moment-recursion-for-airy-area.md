# Takács moment recursion for the Brownian excursion area

All positive integer moments of the Brownian excursion area $\mathcal{A} = \int_0^1 e(t)\,dt$ are given in closed form by Takács–Wright constants satisfying a quadratic Riccati recursion, and these moments uniquely determine the Airy distribution.

Define the **Takács–Wright constants** $(K_r)_{r \ge 0}$ recursively by $K_0 = -\frac{1}{2}$ and, for every integer $r \ge 1$,

$$
K_r = \frac{3r - 4}{4}\,K_{r-1} + \sum_{j=1}^{r-1} K_j K_{r-j}
$$

(so $K_1 = \frac{1}{8}$, $K_2 = \frac{5}{64}$, $K_3 = \frac{15}{128}$, $K_4 = \frac{1105}{4096}$). Then for every integer $k \ge 1$, the $k$-th moment of the standard Brownian excursion area $\mathcal{A} = \int_0^1 e(t)\,dt$ is finite and equals

$$
\mathbb{E}[\mathcal{A}^k] = \frac{4\sqrt{\pi}\,k!}{2^{k/2}\,\Gamma\bigl((3k - 1)/2\bigr)}\,K_k.
$$

In particular,

$$
\mathbb{E}[\mathcal{A}] = \sqrt{\frac{\pi}{8}}, \qquad \mathbb{E}[\mathcal{A}^2] = \frac{5}{12}, \qquad \mathbb{E}[\mathcal{A}^3] = \frac{15}{64}\sqrt{\frac{\pi}{2}}, \qquad \mathbb{E}[\mathcal{A}^4] = \frac{221}{1008}.
$$

Furthermore, the moment sequence grows as $\mathbb{E}[\mathcal{A}^k] = O\bigl((k / (12 e))^{k/2} k\bigr)$, so $\sum_{k=1}^{\infty} (\mathbb{E}[\mathcal{A}^k])^{-1/(2k)} = \infty$ and the Airy distribution is uniquely determined by its moments.

## Depends on

- [Airy distribution of the Brownian excursion area](airy-distribution-of-brownian-excursion-area.md)
- [Louchard–Takács Laplace transform of the Airy distribution](louchard-takacs-laplace-transform-of-airy-distribution.md)

## Proof depends on

- [Louchard–Takács Laplace transform of the Airy distribution](louchard-takacs-laplace-transform-of-airy-distribution.md)

## Sources

- L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23(3) (1991), 557–585, Theorem 2, [Cambridge Core](https://doi.org/10.2307/1427622).
- S. Janson, *Brownian excursion area, Wright's constants in graph enumeration, and other Brownian areas*, Probab. Surv. 4 (2007), 80–145, Section 2, equations (6) and (7), Section 7, equation (53), and Table 1, [Project Euclid](https://doi.org/10.1214/07-PS104).
