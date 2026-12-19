# Normal approximation under dependency graphs (Baldi-Rinott)

Sums of random variables with a dependency graph of bounded degree are close to normal in Wasserstein distance, with an explicit bound in the degree, the third and fourth moments and the variance; Baldi and Rinott proved the first such bound.

**Theorem (dependency-graph normal approximation; Baldi and Rinott, Wasserstein form).** Let $X_1,\dots,X_n$ be random variables with $EX_i^4<\infty$ and let $G$ be a graph on $\{1,\dots,n\}$ that is a dependency graph: for all disjoint $A,B\subset\{1,\dots,n\}$ with no edge of $G$ between $A$ and $B$, the families $(X_i)_{i\in A}$ and $(X_j)_{j\in B}$ are independent. Let $N_i$ be the closed neighbourhood of $i$ (that is, $i$ and its neighbours) and $D=\max_i|N_i|$. Let $Y_i=X_i-EX_i$, $\sigma^2=\operatorname{Var}\big(\sum_iX_i\big)>0$, $W=\sigma^{-1}\sum_iY_i$ and $Z\sim N(0,1)$. Then

$$
d_W\big(\mathcal L(W),N(0,1)\big)\le\frac{D^2}{\sigma^3}\sum_{i=1}^nE|Y_i|^3+\frac{2\sqrt2\,D^{3/2}}{\sqrt\pi\,\sigma^2}\Big(\sum_{i=1}^nEY_i^4\Big)^{1/2}.
$$

In particular, if $|X_i|\le B$ almost surely, then $d_W\le8nD^2B^3/\sigma^3+8\sqrt{2/\pi}\,D^{3/2}\sqrt n\,B^2/\sigma^2$. The weaker hypothesis that each single $X_i$ is independent of $(X_j)_{j\notin N_i}$ does not suffice and is not used here. Baldi and Rinott proved a Kolmogorov-distance bound for bounded summands with a dependency graph.

## Expansion

Let $f$ solve the Stein equation for a $1$-Lipschitz test function, so that $\|f'\|_\infty\le\sqrt{2/\pi}$ and $\|f''\|_\infty\le2$. Put $V_i=\sigma^{-1}\sum_{j\in N_i}Y_j$ and $W_i=W-V_i$; the dependency-graph property makes $Y_i$ independent of $W_i$, so $E[Wf(W)]=\sigma^{-1}\sum_iE[Y_i(f(W)-f(W_i))]=E[f'(W)T]-R$ with $T=\sigma^{-1}\sum_iY_iV_i$ and $|R|\le\sigma^{-1}\sum_iE|Y_i|V_i^2$. Since $E[Y_iY_j]=0$ for $j\notin N_i$, $ET=1$, so $|E[f'(W)-Wf(W)]|\le\sqrt{2/\pi}\sqrt{\operatorname{Var}T}+|R|$. By Hölder, $E|Y_iY_jY_k|\le\frac13\sum E|Y|^3$, and the symmetry of neighbourhoods ($j\in N_i\iff i\in N_j$) counts each index at most $3D^2$ times, giving $|R|\le D^2\sigma^{-3}\sum_iE|Y_i|^3$. For $\operatorname{Var}T=\sigma^{-4}\sum\operatorname{Cov}(Y_iY_j,Y_kY_l)$ over $j\in N_i$, $l\in N_k$, the dependency-graph property kills every term with $\{k,l\}$ disjoint from and not adjacent to $\{i,j\}$; each remaining $|\operatorname{Cov}|\le\frac14(EY_i^4+EY_j^4+EY_k^4+EY_l^4)$, and each index occurs in at most $16D^3$ surviving quadruples, so $\operatorname{Var}T\le4D^3\sigma^{-4}\sum_iEY_i^4$. Pages needed: dependency graphs and the Stein solution bounds.

## Depends on

- [Stein's method Wasserstein bound for sums of independent variables](stein-wasserstein-bound-for-independent-sums.md)

## Proof depends on

- [Stein's method Wasserstein bound for sums of independent variables](stein-wasserstein-bound-for-independent-sums.md)

## Sources

- N. Ross, Fundamentals of Stein's method, Probability Surveys 8 (2011), 210-293, Theorem 3.5 (numbering of arXiv:1109.1880v1), <https://doi.org/10.1214/11-PS182>
- P. Baldi and Y. Rinott, On normal approximations of distributions in terms of dependency graphs, Annals of Probability 17(4) (1989), 1646-1650, main theorem (Kolmogorov-distance version), <https://doi.org/10.1214/aop/1176991178>
