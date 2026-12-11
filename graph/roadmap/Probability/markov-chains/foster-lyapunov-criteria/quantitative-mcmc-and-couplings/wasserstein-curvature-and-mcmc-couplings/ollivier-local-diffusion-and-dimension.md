# Local diffusion and dimension of a Markov kernel

Let $(E,d)$ be a Polish metric space with its Borel sets and let $P$ be a Markov kernel on $E$ whose transition probabilities $P_x=P(x,\cdot)$ have finite first moment. Its squared **local diffusion constant** and **local Lipschitz variance scale** are

$$
\sigma(x)^2=\frac12\int_E^-\int_E^- d(y,z)^2\,P_x(dy)P_x(dz),\qquad
A(x)=\sup_{\varphi:\operatorname{supp}P_x\to\mathbb R,\ \|\varphi\|_{\mathrm{Lip}}\le1}\operatorname{Var}_{P_x}(\varphi).
$$

Here $\int^-$ denotes the lower Lebesgue integral, allowing $+\infty$. For the variance, regard $P_x$ as a probability law on $B_x=\operatorname{supp}P_x$ and use the metric restricted to $B_x$. The mean $m_\varphi=\int_{B_x}\varphi\,dP_x$ is a finite real Bochner integral by the first-moment and Lipschitz assumptions. The variance is $\operatorname{Var}_{P_x}(\varphi)=\int_{B_x}^- (\varphi-m_\varphi)^2\,dP_x$, possibly $+\infty$. When $0<\sigma(x)^2<\infty$, the **local dimension** is $n_x=\sigma(x)^2/A(x)\ge1$, with a positive numerator divided by zero read as $+\infty$. In bounds using $\sigma(x)^2/n_x$, use the variance scale $A(x)$ directly, in particular $A(x)=0$ for a point-mass transition. For a positive curvature lower bound $\kappa$, the corresponding local variance proxy is $D_x^2=A(x)/\kappa$.

## Depends on

- [Canonical Markov chain measure](../../../construction-of-markov-chains/markov-chain-measure.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009), 810–864 ([DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001)); [author copy](https://www.yann-ollivier.org/rech/publs/curvmarkov.pdf), Definition 18, pp. 14–15, for the diffusion constant, supremum in the denominator of local dimension, and the inequality $n_x\ge1$; Theorem 33, p. 29, for the local variance proxy.
- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Ann. Probab. 38 (2010), 2418–2442 ([DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541)); [electronic reprint, arXiv:0904.1312v2](https://arxiv.org/pdf/0904.1312v2), §1.1, pp. 4–5, for the equivalent ratio notation and local diffusion constant.
