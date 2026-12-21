# Conditional moments of a Gaussian-perturbed minibatch gradient

Let $R,d,m$ be positive integers with $m\le R$, and let $f_1,\ldots,f_R:\mathbb R^d\to\mathbb R$ be differentiable. Set $F=R^{-1}\sum_{j=1}^R f_j$ and suppose $\nabla F$ is Lipschitz. Write $\|\cdot\|_2$ for the Euclidean norm. Let $Y$ be an $\mathbb R^d$-valued random variable. Suppose $\|\nabla f_j(Y)\|_2\le C$ almost surely for each $1\le j\le R$, where $C>0$, and $R^{-1}\sum_{j=1}^R\|\nabla f_j(x)-\nabla F(x)\|_2^2\le\varsigma^2$ for every $x\in\mathbb R^d$, where $\varsigma\ge 0$. Let $A$ be a uniform $m$-element subset of $\{1,\ldots,R\}$ independent of $Y$, and set $\widetilde H=m^{-1}\sum_{j\in A}\nabla f_j(Y)+Z$. Here $Z$ is independent of $(Y,A)$ and is centered Gaussian with covariance $(2C\sigma_g/m)^2 I_d$, with $\sigma_g>0$ and $I_d$ the identity matrix. Then almost surely

$$
\mathbb E[\widetilde H\mid Y]=\nabla F(Y),\qquad
\mathbb E[\|\widetilde H-\nabla F(Y)\|_2^2\mid Y]\le \frac{\varsigma^2}{m}+\frac{8C^2d\sigma_g^2}{m^2}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Noble, A. Bellet, and A. Dieuleveut, "Differentially Private Federated Learning on Heterogeneous Data," AISTATS (2022), PMLR 151, https://proceedings.mlr.press/v151/noble22a.html, Appendix C.1, Lemma C.1.
