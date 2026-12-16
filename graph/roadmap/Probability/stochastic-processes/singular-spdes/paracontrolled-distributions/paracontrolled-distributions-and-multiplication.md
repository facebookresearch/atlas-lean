# Paracontrolled distributions and multiplication theorem

A distribution $f \in \mathcal{C}^\alpha$ is paracontrolled by a reference distribution $g \in \mathcal{C}^\alpha$ if $f - f' \prec g$ has higher regularity $\mathcal{C}^{\alpha + \beta}$, enabling continuous multiplication with a singular field $h \in \mathcal{C}^\gamma$ once $g \circ h$ is given.

Let $\alpha \in \mathbb{R}$, $\beta \in (0, 1)$, and $g \in \mathcal{C}^\alpha(M)$ ($M = \mathbb{T}^d$ or $\mathbb{R}^d$). The Banach space $\mathcal{D}^\beta_g$ of **distributions paracontrolled by $g$** consists of pairs $(f, f') \in \mathcal{C}^\alpha \times \mathcal{C}^\beta$ such that the remainder

$$
f^\# := f - f' \prec g
$$

belongs to $\mathcal{C}^{\alpha + \beta}$, endowed with the norm $\|(f, f')\|_{\mathcal{D}^\beta_g} := \|f'\|_{\mathcal{C}^\beta} + \|f^\#\|_{\mathcal{C}^{\alpha + \beta}}$. (Notice the exact analogy with Gubinelli controlled rough paths $Y_t - Y_s = Y'_s (X_t - X_s) + R_{s,t}$, where the low-frequency factor $f'$ plays the role of the Gubinelli derivative.)

**Theorem (Multiplication of a paracontrolled distribution by a singular distribution).** Suppose $\alpha \in \mathbb{R}$, $\beta \in (0, 1)$, and $\gamma \in \mathbb{R}$ satisfy $\alpha + \gamma < 0$ and $\alpha + \beta + \gamma > 0$. Assume $g \in \mathcal{C}^\alpha$ and $h \in \mathcal{C}^\gamma$ are equipped with a prescribed resonant product $g \circ h \in \mathcal{C}^{\alpha + \gamma}$ (constructed, e.g., as a renormalized stochastic limit). Then for every $(f, f') \in \mathcal{D}^\beta_g$, the product

$$
f \cdot h := f \prec h + f \succ h + f'\, (g \circ h) + C(f', g, h) + f^\# \circ h
$$

belongs to $\mathcal{C}^{\min(\alpha, \gamma, \alpha + \gamma)}$ and depends jointly continuously on $((f, f'), (g, h, g \circ h))$.

## Depends on

- [Gubinelli–Imkeller–Perkowski commutator lemma for paraproducts](gip-commutator-lemma-for-resonant-products.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Proof depends on

- [Gubinelli–Imkeller–Perkowski commutator lemma for paraproducts](gip-commutator-lemma-for-resonant-products.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Sources

- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Section 2.2, equations (8)–(9), and Section 2.3, Lemma 2.4, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
