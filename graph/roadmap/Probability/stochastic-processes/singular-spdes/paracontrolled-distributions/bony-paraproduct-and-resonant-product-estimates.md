# Bony paraproduct decomposition and resonant product estimates

Bony's decomposition splits a formal product $f g = f \prec g + f \circ g + f \succ g$ into two always-well-defined paraproducts and a resonant product $f \circ g$, which defines a bounded bilinear map on $\mathcal{C}^\alpha \times \mathcal{C}^\beta$ whenever $\alpha + \beta > 0$.

For tempered distributions $f, g \in \mathcal{S}'(M)$ ($M = \mathbb{R}^d$ or $\mathbb{T}^d$) with Littlewood–Paley blocks $\Delta_j$ and partial sums $S_{j-1} f = \sum_{k=-1}^{j-2} \Delta_k f$, define Bony's **paraproduct** $f \prec g$ and **resonant product** $f \circ g$ formally by

$$
f \prec g := \sum_{j \ge 1} S_{j-1} f\, \Delta_j g, \qquad f \circ g := \sum_{|j - k| \le 1} \Delta_j f\, \Delta_k g, \qquad f \succ g := g \prec f,
$$

so that $f g = f \prec g + f \circ g + f \succ g$ whenever the resonant series converges in $\mathcal{S}'(M)$.

**Theorem (Bony paraproduct and resonant estimates).** Let $\alpha, \beta \in \mathbb{R}$.

1. *(Paraproduct bounds.)* The paraproduct $(f, g) \mapsto f \prec g$ is a bounded bilinear map from $\mathcal{C}^\alpha \times \mathcal{C}^\beta$ to $\mathcal{C}^\beta$ whenever $\alpha > 0$, and from $\mathcal{C}^\alpha \times \mathcal{C}^\beta$ to $\mathcal{C}^{\alpha + \beta}$ whenever $\alpha < 0$ (and from $L^\infty \times \mathcal{C}^\beta$ to $\mathcal{C}^\beta$):

$$
\|f \prec g\|_{\mathcal{C}^\beta} \lesssim \|f\|_{L^\infty} \|g\|_{\mathcal{C}^\beta}, \qquad \|f \prec g\|_{\mathcal{C}^{\alpha + \beta}} \lesssim \|f\|_{\mathcal{C}^\alpha} \|g\|_{\mathcal{C}^\beta} \quad (\alpha < 0).
$$

2. *(Resonant product bound.)* Whenever $\alpha + \beta > 0$, the resonant series $\sum_{|j - k| \le 1} \Delta_j f\,\Delta_k g$ converges unconditionally in $\mathcal{S}'(M)$ and defines a bounded bilinear map $\circ : \mathcal{C}^\alpha \times \mathcal{C}^\beta \to \mathcal{C}^{\alpha + \beta}$ satisfying

$$
\|f \circ g\|_{\mathcal{C}^{\alpha + \beta}} \lesssim \|f\|_{\mathcal{C}^\alpha} \|g\|_{\mathcal{C}^\beta}.
$$

Consequently, when $\alpha + \beta > 0$, the product $f g = f \prec g + f \circ g + f \succ g$ is well-defined and continuous from $\mathcal{C}^\alpha \times \mathcal{C}^\beta$ into $\mathcal{C}^{\min(\alpha, \beta)}$; when $\alpha + \beta \le 0$, the resonant term $f \circ g$ is the sole obstruction to multiplying $f$ and $g$.

## Depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)

## Sources

- H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential Equations*, Springer (2011), Chapter 2, Theorems 2.82 and 2.85, [Springer](https://doi.org/10.1007/978-3-642-16830-7).
- M. Gubinelli, P. Imkeller, and N. Perkowski, *Paracontrolled distributions and singular PDEs*, Forum Math. Pi 3 (2015), e6, Section 2.1, Lemma 2.1, [Cambridge](https://doi.org/10.1017/fmp.2015.2).
