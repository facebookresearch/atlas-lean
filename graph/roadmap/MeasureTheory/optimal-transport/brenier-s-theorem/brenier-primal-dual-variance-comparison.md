# Primal-to-dual variance comparison for convex transport potentials

**Lemma (Delalande and Mérigot, Proposition 3.1, variance estimate).** Let $\rho$ be a probability measure with a Lebesgue density supported on a compact convex set $X\subset\mathbb R^d$. Let $\phi_0,\phi_1$ be bounded convex functions on $X$. For $k=0,1$, write $\mu_k=(\nabla\phi_k)_\#\rho$ for the distribution of the gradient under $\rho$, and define $\psi_k(y)=\sup_{x\in X}(x\cdot y-\phi_k(x))$, where $x\cdot y$ is the Euclidean inner product. Put $\eta=(\mu_0+\mu_1)/2$. For a probability measure $\lambda$, write $\operatorname{Var}_\lambda(f)=\inf_{a\in\mathbb R}\int |f-a|^2\,d\lambda$. Then

$$\operatorname{Var}_\rho(\phi_1-\phi_0)\le 2\operatorname{Var}_\eta(\psi_1-\psi_0).$$

## Proof

Where $\phi_1\ge\phi_0$, Fenchel–Young equality for $\phi_1$ and inequality for $\phi_0$ give $(\psi_0-\psi_1)(\nabla\phi_1)\ge\phi_1-\phi_0$ almost everywhere. On the complementary set, exchanging the indices gives the opposite comparison with $\nabla\phi_0$. Squaring and integrating over the two sets bounds the squared difference of the primal functions by the squared difference of their conjugates integrated against $\mu_0+\mu_1$. Subtracting a constant from $\phi_1$ adds the same constant to $\psi_1$; minimizing the resulting bound over this constant gives the variance estimate.

## Sources

- A. Delalande and Q. Mérigot, *Quantitative stability of optimal transport maps under variations of the target measure*, Duke Mathematical Journal 172 (2023), no. 17, <https://doi.org/10.1215/00127094-2022-0106>. [Authors' manuscript](https://arxiv.org/pdf/2103.05934v2), §3, Proposition 3.1 (p. 16) and its proof (p. 18).
