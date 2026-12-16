# Master theorem for the squared error of regularized M-estimators

Under Gaussian design in the proportional regime $m/n \to \delta$, the squared error $\frac{1}{n}\|\hat{x} - x_0\|_2^2$ of a convex regularized M-estimator converges in probability to $\alpha_*^2$, where $\alpha_*$ is the unique optimal error radius of a deterministic four-variable convex–concave min-max problem built from Moreau envelopes.

Work in the setting of [regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): a sequence of linear models $y = A x_0 + z$ with $A \in \mathbb{R}^{m \times n}$ having i.i.d. $\mathcal{N}(0, 1/n)$ entries and $m/n \to \delta \in (0, \infty)$, a proper continuous convex loss $\mathcal{L}$ with $\min\mathcal{L} = 0$ and the stated normalization, a proper continuous convex regularizer $f$, a fixed $\lambda > 0$, the summary functionals $L$ and $F$, and the scalar performance objective $\mathcal{D}$, whose terms involving division by $\alpha$ or $\beta$ take their limiting values at $\alpha = 0$ and $\beta = 0$.

**Theorem (Master Theorem; Thrampoulidis, Theorem 4.2.1).** Let $\hat{x}$ be a minimizer of $\mathcal{L}(y - A x) + \lambda f(x)$ over $x \in \mathbb{R}^n$, and suppose Assumptions 1 and 2 hold. If the scalar performance optimization problem

$$
\inf_{\alpha \ge 0,\, \tau_g > 0}\; \sup_{\beta \ge 0,\, \tau_h > 0}\; \mathcal{D}(\alpha, \tau_g, \beta, \tau_h),
\qquad
\mathcal{D}(\alpha, \tau_g, \beta, \tau_h) = \frac{\beta\tau_g}{2} + \delta \cdot L\Bigl(\alpha, \frac{\tau_g}{\beta}\Bigr) - \frac{\alpha\tau_h}{2} - \frac{\alpha\beta^2}{2\tau_h} + \lambda \cdot F\Bigl(\frac{\alpha\beta}{\tau_h}, \frac{\alpha\lambda}{\tau_h}\Bigr),
$$

has a unique minimizer $\alpha_*$ in the variable $\alpha$, then

$$
\frac{1}{n}\|\hat{x} - x_0\|_2^2 \xrightarrow{\;P\;} \alpha_*^2 \qquad \text{as } n \to \infty,
$$

where the convergence in probability is over the randomness of $A$, $z$ and $x_0$.

## Depends on

- [Regularized M-estimation in the proportional regime](regularized-m-estimation-proportional-regime.md): the model, the estimator, Assumptions 1 and 2 and the scalar performance objective $\mathcal{D}$

## Proof depends on

- [CGMT transfer for the error of a regularized M-estimator](m-estimator-cgmt-transfer.md): concentration of $\|\hat{w}\|_2$ at $\alpha_*$ from the separation of the auxiliary optimization's values
- [Scalarization of the auxiliary optimization of a regularized M-estimator](m-estimator-auxiliary-scalarization.md): the auxiliary optimization's value as a four-variable scalar min-max
- [Convergence of the scalarized auxiliary optimization of a regularized M-estimator](m-estimator-auxiliary-convergence.md): convergence of the scalar min-max values and their separation away from $\alpha_*$

## Proof sketch

Fix $\varepsilon > 0$, $K_\alpha > \alpha_*$ and a large $K_\beta$, and write $\hat{w} := (\hat{x} - x_0)/\sqrt{n}$. By the scalarization lemma, the auxiliary optimization's value $\phi(g, h)$, and its value $\phi_{\mathcal{S}^c}(g, h)$ restricted to $|\|w\|_2 - \alpha_*| \ge \varepsilon$, are the scalar min-max values up to the same additive term. By the convergence lemma these converge in probability to constants $\bar{\phi} < \bar{\phi}_{\mathcal{S}^c}$. The CGMT transfer lemma then gives $|\|\hat{w}\|_2 - \alpha_*| < \varepsilon$ with probability tending to one.

## Sources

- C. Thrampoulidis, *Recovering Structured Signals in High Dimensions via Non-Smooth Convex Optimization: Precise Performance Analysis*, Ph.D. thesis, California Institute of Technology, 2016 (defended May 17, 2016), [doi:10.7907/Z998850V](https://doi.org/10.7907/Z998850V), <https://thesis.caltech.edu/9836/07/main.pdf>: §4.2, Theorem 4.2.1 with remarks (i)–(iii) (p. 45), the outline of its proof in Chapter 5 (pp. 60–67) and the proof in Appendix B.1 (pp. 189–196).
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-estimators in High-dimensions", [arXiv:1601.06233v1](https://arxiv.org/abs/1601.06233v1) (January 2016), cited in the thesis as [TAH16]: the same theorem as Theorem 3.1, with remarks (i)–(iii) (p. 7), the outline in §6 (pp. 24–29) and the proof in §A.5 (p. 43). A revised version appeared in *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720); it was not read, and nothing here rests on it.
