# Scalar comparison programs for regularized M-estimation

Use the [Moreau summary data](m-estimation-moreau-summary-assumptions.md) and the constants and Gaussian vectors of the [normalized comparison problems](m-estimation-normalized-comparison-problems.md). The four-variable scalar auxiliary problem is

$$
\inf_{\substack{0\le\alpha\le K_\alpha\\\tau_g>0}}
\sup_{\substack{0\le\beta\le K_\beta\\\tau_h>0}}
\left\{\frac{\beta\tau_g}{2}+
\frac1n e_{\mathcal L}\left(\alpha g+z;\frac{\tau_g}{\beta}\right)
-\begin{cases}
\displaystyle\frac{\alpha\tau_h}{2}+\frac{\beta^2\alpha}{2\tau_h}\frac{\|h\|_2^2}{n}
-\frac\lambda n e_f\left(\frac{\beta\alpha}{\tau_h}h+x_0;\frac{\alpha\lambda}{\tau_h}\right),&\alpha>0,\\
\displaystyle-\frac\lambda n f(x_0),&\alpha=0.
\end{cases}\right\}.
$$

Define the centered random objective by

$$
\begin{aligned}
\mathcal R_n(\alpha,\tau_g,\beta,\tau_h;g,h,z,x_0)
={}&\frac{\beta\tau_g}{2}
+\frac{e_{\mathcal L}(\alpha g+z;\tau_g/\beta)-\mathcal L(z)}{n}\\
&-\begin{cases}
\displaystyle
\frac{\alpha\tau_h}{2}
+\frac{\beta^2\alpha}{2\tau_h}\frac{\|h\|_2^2}{n}
-\frac{\lambda}{n}
\left[
e_f\!\left(\frac{\beta\alpha}{\tau_h}h+x_0;
\frac{\alpha\lambda}{\tau_h}\right)-f(x_0)
\right],&\alpha>0,\\
0,&\alpha=0.
\end{cases}
\end{aligned}
$$

Define the random scalar optimal cost by

$$
\phi(g,h,z,x_0)
:=\inf_{\substack{0\le\alpha\le K_\alpha\\\tau_g>0}}
\sup_{\substack{0\le\beta\le K_\beta\\\tau_h>0}}
\mathcal R_n(\alpha,\tau_g,\beta,\tau_h;g,h,z,x_0).
$$

Define the deterministic comparison objective by

$$
\mathcal D(\alpha,\tau_g,\beta,\tau_h):=
\begin{cases}
\displaystyle\frac{\beta\tau_g}{2}+\delta L\left(\alpha,\frac{\tau_g}{\beta}\right),&\beta>0,\\
-\delta L_0,&\beta=0
\end{cases}
-\begin{cases}
\displaystyle\frac{\alpha\tau_h}{2}+\frac{\alpha\beta^2}{2\tau_h}
-\lambda F\left(\frac{\alpha\beta}{\tau_h},\frac{\alpha\lambda}{\tau_h}\right),&\alpha>0,\\
0,&\alpha=0.
\end{cases}
$$

Its scalar domain is $\alpha,\beta\ge0$ and $\tau_g,\tau_h>0$. For $\mathcal A\subseteq[0,\infty)$, define its deterministic optimal cost by

$$
\bar\phi_{\mathcal A}:=\inf_{\substack{\alpha\in\mathcal A\\\tau_g>0}}
\sup_{\substack{\beta\ge0\\\tau_h>0}}\mathcal D(\alpha,\tau_g,\beta,\tau_h).
$$

When the minimizing radius for $\mathcal A=[0,\infty)$ is unique and finite, denote it by $\alpha_*\ge0$.

## Depends on

- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md)
- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md)

## Proof depends on

None.

## Expansion

- Define the scalar objectives at $\beta=0$, including the case $L_0=+\infty$ (Thrampoulidis–Abbasi–Hassibi, Appendix A, Scalarization).

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Section 3, Master Theorem; Appendix A, Scalarization, Convergence analysis, and Lemma A.5, deterministic comparison program (arXiv:1601.06233v1); misprint: the source prints $+\frac{\lambda}{n}f(x_0)$ in the subtracted $\alpha=0$ branch, which contradicts the $\alpha\to0^+$ limit of the $\alpha>0$ branch.
