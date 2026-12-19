# Complete-data density of Gaussian-mixture AMICA

The complete-data density of the Gaussian-mixture AMICA model is the density of an observation together with the latent labels that the EM algorithm treats as missing: the index of the active ICA model and, for each source, the index of the active Gaussian subcomponent.

**Definition.** Let $d \ge 2$, $M \ge 1$ and $m_1, \dots, m_d \ge 1$, and let $\Theta = \{(\gamma_h, W^{(h)}, c^{(h)}, \{\alpha_{hij}, \mu_{hij}, \sigma_{hij}^2\})\}$ be a parameter tuple of the [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md): $\gamma_h > 0$ with $\sum_{h=1}^M \gamma_h = 1$, $W^{(h)} \in \mathrm{GL}(d, \mathbb{R})$, $c^{(h)} \in \mathbb{R}^d$, $\alpha_{hij} > 0$ with $\sum_{j=1}^{m_i} \alpha_{hij} = 1$, $\mu_{hij} \in \mathbb{R}$ and $\sigma_{hij}^2 > 0$. Write

$$
\mathcal{N}(s; \mu, \sigma^2) = \frac{1}{\sqrt{2\pi\sigma^2}} \exp\!\left(-\frac{(s - \mu)^2}{2\sigma^2}\right)
$$

for the one-dimensional Gaussian density, and, for $x \in \mathbb{R}^d$, write $y^{(h)}(x) = W^{(h)}(x - c^{(h)}) \in \mathbb{R}^d$ for the source estimate of model $h$, with coordinates $y^{(h)}_1(x), \dots, y^{(h)}_d(x)$. The **label set** is the finite set

$$
\mathcal{Z} = \{(h, j_1, \dots, j_d) : 1 \le h \le M,\ 1 \le j_i \le m_i \text{ for } i = 1, \dots, d\},
$$

with $M\, m_1 \cdots m_d$ elements. The **complete-data density** of $\Theta$ at $x \in \mathbb{R}^d$ and a label $(h, j) = (h, j_1, \dots, j_d) \in \mathcal{Z}$ is

$$
p_\Theta(x, h, j) = \gamma_h\, \bigl|\det W^{(h)}\bigr| \prod_{i=1}^d \alpha_{h i j_i}\, \mathcal{N}\!\left(y^{(h)}_i(x); \mu_{h i j_i}, \sigma_{h i j_i}^2\right).
$$

In the generative model, $h$ is the index of the active ICA model, drawn with probability $\gamma_h$, and $j_i$ is the index of the Gaussian subcomponent of source $i$ in model $h$, drawn independently with probability $\alpha_{h i j_i}$.

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Palmer, Makeig, Kreutz-Delgado and Rao take source densities that are mixtures of Gaussian scale mixtures, with precisions $\beta_{hij}$ in place of variances, and place the model offset in source coordinates, $x = A_h(s + c_h)$, so that their source estimate is $W_h x - c_h$ (Section 2, Section 4, Equation (14)). The Gaussian case is the one where every scale mixture is a single Gaussian, with $\beta_{hij} = 1/\sigma_{hij}^2$; the offset convention here, $x = A^{(h)} s + c^{(h)}$, is that of the linked model page, and the two conventions correspond under $c_h = W_h c^{(h)}$. Section 4 of the source introduces the model index $h_t$ and the subcomponent indices $j_{it}$ of an observation $x(t)$ as the latent variables of its EM algorithm, and its Equations (15) and (16) define the factors $Q_{hijt} = \alpha_{hij} \sqrt{\beta_{hij}}\, q_{hij}(y_{hijt})$ and $L_{ht} = \gamma_h |\det W_h| \prod_{i} \sum_{j} Q_{hijt}$.

## Sources

- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE International Conference on Acoustics, Speech and Signal Processing (ICASSP)*, 2008, 1805–1808, Section 2 and Section 4, Equations (14)–(16), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982); authors' copy: <https://sccn.ucsd.edu/~jason/icassp08.pdf>.
