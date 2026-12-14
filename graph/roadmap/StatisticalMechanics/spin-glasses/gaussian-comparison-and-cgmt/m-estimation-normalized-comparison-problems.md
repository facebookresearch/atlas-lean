# Normalized comparison problems for regularized M-estimation

Use the model, loss $\mathcal L$, regularizer $f$, and $\lambda$ of the [Moreau summary assumptions](m-estimation-moreau-summary-assumptions.md). The normalized error variable is $w=(x-x_0)/\sqrt n\in\mathbb R^n$. Define

$$
J_n(w):=\frac{\mathcal L(z-\sqrt nAw)+\lambda f(x_0+\sqrt nw)}{n}.
$$

For positive finite constants $K_\alpha,K_\beta$, put

$$
\mathcal S_w:=\{w\in\mathbb R^n:\|w\|_2\le K_\alpha\},\qquad
\mathcal S_u:=\{u\in\mathbb R^m:\|u\|_2\le K_\beta\}.
$$

The unbounded and bounded primary minimizations are, respectively, $\min_{w\in\mathbb R^n}J_n(w)$ and $\min_{w\in\mathcal S_w}J_n(w)$. The source's bounded dual formulation is

$$
\min_{\substack{w\in\mathcal S_w\\v\in\mathbb R^m}}\max_{u\in\mathcal S_u}
\left\{\frac{-u^T(\sqrt nA)w+u^Tz-u^Tv}{\sqrt n}
+\frac{\mathcal L(v)+\lambda f(x_0+\sqrt nw)}{n}\right\}.
$$

Here $v$ and $u$ are the residual and equality-constraint dual variables used in Appendix A, Identifying the (PO).

With the standard Gaussian vectors $g\in\mathbb R^m,h\in\mathbb R^n$ of the [primary and auxiliary Gaussian comparison setting](gaussian-bilinear-primary-and-auxiliary-optimization.md), the source's vector auxiliary optimization is

$$
\min_{\substack{w\in\mathcal S_w\\v\in\mathbb R^m}}
\max_{\substack{u\in\mathcal S_u\\s\in\mathbb R^n}}
\left\{\frac{\|w\|_2g^Tu-\|u\|_2h^Tw+u^Tz-u^Tv}{\sqrt n}
+\frac{\mathcal L(v)+\lambda s^Tx_0+\lambda\sqrt n s^Tw-\lambda f^*(s)}{n}\right\}.
$$

The symbol $f^*$ is the source's regularizer-conjugate notation. Denote this auxiliary optimal cost by $\phi(g,h)$, retaining the source's suppression of $z,x_0$ from the notation. For a set $\mathcal S\subseteq\mathbb R^n$, $\phi_{\mathcal S^c}(g,h)$ denotes the same optimal cost with the further constraint $w\notin\mathcal S$.

## Depends on

- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md): model and convex loss and regularizer.
- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): Gaussian primary and auxiliary formulations.

## Proof depends on

None; this page defines optimization problems.

## Expansion

Retain the source definition and domain convention for $f^*$ and the residual-variable scaling used in the Lagrange-dual reformulation. The preceding equality-constrained display in Identifying the (PO) uses $\mathcal L(\sqrt n v)$ and $v=z-\sqrt nAw$, whereas the displayed dual problem uses $\mathcal L(v)$ and $-u^Tv$. No equivalence is asserted on this definition page. The source does not state a convention for a restricted problem with an empty feasible set; retain that convention before treating such costs as defined.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, Preliminaries and The CGMT for M-estimators: Boundedness of the Error, Identifying the (PO), and The (AO). Numbering follows the arXiv copy 1601.06233, v1.
