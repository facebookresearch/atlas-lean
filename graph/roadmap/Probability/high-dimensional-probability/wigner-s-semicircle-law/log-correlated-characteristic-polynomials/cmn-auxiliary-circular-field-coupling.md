# Uniform approximation by the auxiliary circular field

Fix $\beta>0$. Let $E_j$, $G_j$ and $\Theta_j$, $j\ge 0$, be jointly independent, with $E_j$ exponential of rate one, $G_j$ gamma of shape $\beta(j+1)/2$ and rate one, and $\Theta_j$ uniform on $[0,2\pi)$. Set

$$
\gamma_j=\sqrt{\frac{E_j}{E_j+G_j}}\,e^{i\Theta_j},\qquad \xi_j=-\sqrt{E_j}\,e^{i\Theta_j}.
$$

Use the relative-angle form of the [Prüfer recursion](circular-beta-ensemble-and-prufer-phases.md): for $k\ge 0$ and real $\theta$, set

$$
L_k(\theta)=\sum_{j=0}^{k-1}\log(1-\gamma_j e^{i\psi_j(\theta)}),\qquad
\psi_k(\theta)=(k+1)\theta-2\operatorname{Im}\bigl(L_k(\theta)-L_k(0)\bigr).
$$

Here the empty sum is zero, and the logarithm of each factor is the branch on the right half-plane that is real on the positive axis. In this parametrization $L_k(\theta)=\log\Phi_k^*(e^{i\theta})$ for the reversed monic polynomials driven by the corresponding infinite Verblunsky sequence. The auxiliary field is

$$
Z_k(\theta)=\sum_{j=0}^{k-1}\frac{\xi_j e^{i\psi_j(\theta)}}{\sqrt{j+1}}.
$$

Then almost surely

$$
\sup_{k\ge 0}\ \sup_{0\le\theta<2\pi}
  \left|L_k(\theta)-\sqrt{\frac2\beta}\, Z_k(\theta)\right|<\infty.
$$

## Depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Proof depends on

- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Expansion

State the relative-phase increment estimates from §2.3, including Corollary 2.8, and the two uniform almost-sure estimates for (3.5) and (3.6) in §§3.1–3.2. These estimates are prerequisites for the uniform comparison; fixed-angle Gaussian marginals do not replace them.

## Sources

- R. Chhaibi, T. Madaule, and J. Najnudel, *On the maximum of the CβE field*, Duke Math. J. 167 (2018), 2243–2345, [DOI](https://doi.org/10.1215/00127094-2018-0016), read in [arXiv:1607.00243v2](https://arxiv.org/abs/1607.00243v2), §2.1, Lemmas 2.3–2.4 and equations (2.3)–(2.6), pp. 10–11 (relative phases), and §3, equations (3.1)–(3.3) and Proposition 3.1, pp. 17–18 (the coupling and comparison). For the estimates used in the proof, see Corollary 2.8, p. 17, and §§3.1–3.2, pp. 20–24.
