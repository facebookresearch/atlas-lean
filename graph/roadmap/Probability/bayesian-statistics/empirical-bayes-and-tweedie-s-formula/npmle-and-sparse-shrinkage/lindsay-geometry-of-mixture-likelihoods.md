# Lindsay's theorem: geometry of the mixture NPMLE

The mixture likelihood is maximized by a discrete mixing distribution with at most as many atoms as distinct observations, the fitted values are unique, and optimality is characterized by a gradient inequality.

**Theorem (Lindsay).** Let $K\ge1$ and let $x_1,\dots,x_K$ be the distinct observed values with multiplicities $n_1,\dots,n_K\ge1$, $n=\sum_kn_k$, let $f(x\mid\theta)\ge0$ for $\theta\in\Theta$, and suppose the likelihood curve $\Gamma=\{(f(x_1\mid\theta),\dots,f(x_K\mid\theta)):\theta\in\Theta\}\subset\mathbb{R}^K$ is compact and contains a point with all coordinates positive. For a probability measure $G$ on $\Theta$ with finite support let $L(G)=\sum_kn_k\log f_G(x_k)\in[-\infty,\infty)$, and let $\mathcal{D}=\{G:f_G(x_k)>0\text{ for all }k\}$, on which $L$ is finite. Then:

1. $\mathcal{D}$ is nonempty, $L=-\infty$ off $\mathcal{D}$, a maximizer $\hat G$ of $L$ exists and lies in $\mathcal{D}$, and the fitted vector $(f_{\hat G}(x_1),\dots,f_{\hat G}(x_K))$ is the same for all maximizers.
2. $\hat G$ can be chosen with at most $K$ support points.
3. For $G\in\mathcal{D}$ let $D_G(\theta)=\sum_kn_kf(x_k\mid\theta)/f_G(x_k)-n$ be the directional derivative of $L$ at $G$ towards $\delta_\theta$. Then $G$ maximizes $L$ if and only if $D_G(\theta)\le0$ for all $\theta\in\Theta$, and in that case $D_G(\theta)=0$ for $G$-almost every $\theta$.

## Expansion

Recast maximization over $G$ as maximization of the strictly concave function $\sum_kn_k\log v_k$ over the convex hull of $\Gamma$, compact by compactness of $\Gamma$. Uniqueness of the fitted vector follows from strict concavity, and Carathéodory's theorem on the boundary of the convex hull gives at most $K$ support points. Derive the gradient characterization from the directional derivative of $L$ at $G$ towards point masses $\delta_\theta$, and its sufficiency from concavity.

## Depends on

- [Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution](kiefer-wolfowitz-npmle-consistency.md)

## Proof depends on

- [Kiefer-Wolfowitz consistency of the nonparametric MLE of a mixing distribution](kiefer-wolfowitz-npmle-consistency.md)

## Sources

- B. G. Lindsay, *The geometry of mixture likelihoods: a general theory*, Annals of Statistics 11(1) (1983), 86–94, <https://doi.org/10.1214/aos/1176346059>.
