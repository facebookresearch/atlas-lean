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

The unbounded and bounded primary minimizations are, respectively, $\min_{w\in\mathbb R^n}J_n(w)$ and $\min_{w\in\mathcal S_w}J_n(w)$. The bounded dual formulation is

$$
\min_{\substack{w\in\mathcal S_w\\v\in\mathbb R^m}}\max_{u\in\mathcal S_u}
\left\{\frac{-u^T(\sqrt nA)w+u^Tz-u^Tv}{\sqrt n}
+\frac{\mathcal L(v)+\lambda f(x_0+\sqrt nw)}{n}\right\}.
$$

Here $v$ and $u$ are the residual and equality-constraint dual variables.

For $s\in\mathbb R^n$, define the [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md) of $f$ by

$$
f^*(s):=\sup_{x\in\mathbb R^n}\{s^Tx-f(x)\}.
$$

With the standard Gaussian vectors $g\in\mathbb R^m,h\in\mathbb R^n$ of the [primary and auxiliary Gaussian comparison setting](gaussian-bilinear-primary-and-auxiliary-optimization.md), the vector auxiliary optimization is

$$
\min_{\substack{w\in\mathcal S_w\\v\in\mathbb R^m}}
\max_{\substack{u\in\mathcal S_u\\s\in\mathbb R^n}}
\left\{\frac{\|w\|_2g^Tu-\|u\|_2h^Tw+u^Tz-u^Tv}{\sqrt n}
+\frac{\mathcal L(v)+\lambda s^Tx_0+\lambda\sqrt n s^Tw-\lambda f^*(s)}{n}\right\}.
$$

Denote this auxiliary optimal cost by $\phi(g,h)$, suppressing $z,x_0$ from the notation. For a set $\mathcal S\subseteq\mathbb R^n$, $\phi_{\mathcal S^c}(g,h)$ denotes the same optimal cost with the further constraint $w\notin\mathcal S$.

## Depends on

- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md): model and convex loss and regularizer.
- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): Gaussian primary and auxiliary formulations.
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md): $f^*$.

## Proof depends on

None; this page defines optimization problems.

## Expansion

Supply the residual-variable scaling in the Lagrange-dual reformulation, reconciling the equality-constrained expression $\mathcal L(\sqrt n v)$ with $v=z-\sqrt nAw$ and the displayed dual terms $\mathcal L(v)$ and $-u^Tv$. Supply the extended-real conventions for $f^*$ and the optimization costs. Supply the convention for a restricted problem with an empty feasible set.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Section 2.1, Notation; Appendix A, Preliminaries and The CGMT for M-estimators: Boundedness of the Error, Identifying the (PO), and The (AO). Numbering follows the arXiv copy 1601.06233, v1.
