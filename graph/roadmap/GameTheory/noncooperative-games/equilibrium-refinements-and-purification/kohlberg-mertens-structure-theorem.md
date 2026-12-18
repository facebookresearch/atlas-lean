# Kohlberg–Mertens structure theorem for Nash equilibria

Fix a finite player set $N$ and nonempty finite pure strategy sets $S_i$, let $S=\prod_i S_i$ and $S_{-i}=\prod_{j\ne i}S_j$, and let $\mathcal{G}=\mathbb{R}^{N\times S}$ be the space of games and $\Sigma=\prod_i\Delta(S_i)$ the space of mixed strategy profiles. Write $G_i(s_i,\sigma_{-i})$ for the expected payoff of the pure strategy $s_i$ against $\sigma_{-i}$. The equilibrium graph is

$$
E=\lbrace (G,\sigma)\in\mathcal{G}\times\Sigma : \sigma\text{ is a mixed Nash equilibrium of } G\rbrace ,
$$

and $p\colon E\to\mathcal{G}$ is the projection $p(G,\sigma)=G$.

Write each game as $G=(\tilde G,g)$, where $g_i(s_i)=|S_{-i}|^{-1}\sum_{s_{-i}\in S_{-i}}G_i(s_i,s_{-i})$ and $\tilde G_i(s)=G_i(s)-g_i(s_i)$; this identifies $\mathcal{G}$ linearly with $\tilde{\mathcal{G}}\times\prod_i\mathbb{R}^{S_i}$, where $\tilde{\mathcal{G}}$ is the subspace of games with $\sum_{s_{-i}}\tilde G_i(s_i,s_{-i})=0$ for all $i$ and $s_i$. Define $\theta\colon E\to\mathcal{G}$ by $\theta(G,\sigma)=(\tilde G,z)$ with

$$
z_i(s_i)=\sigma_i(s_i)+G_i(s_i,\sigma_{-i})\quad\text{for all } i\in N,\quad s_i\in S_i .
$$

1. **Homeomorphism.** $\theta$ is a homeomorphism of $E$ onto $\mathcal{G}$. Its inverse sends $(\tilde G,z)$ to $(G,\sigma)$, where $\sigma_i(s_i)=\max\lbrace z_i(s_i)-v_i,0\rbrace$ for the smallest real number $v_i$ with $\sum_{s_i\in S_i}\max\lbrace z_i(s_i)-v_i,0\rbrace\le 1$, and $G=(\tilde G,g)$ with $g_i=z_i-\sigma_i-\tilde G_i(\cdot,\sigma_{-i})$.
2. **Structure theorem.** The maps $q_t(\tilde G,z)=(\tilde G,tz+(1-t)g)$, where $g$ is the second component of $p(\theta^{-1}(\tilde G,z))$, form a homotopy from $q_0=p\circ\theta^{-1}$ to the identity $q_1$ of $\mathcal{G}$, and the map $(t,x)\mapsto q_t(x)$ on $[0,1]\times\mathcal{G}$ extends continuously to the one-point compactification of $\mathcal{G}$ by fixing the point at infinity. Thus the projection $p$ is, up to the homeomorphism $\theta$, homotopic to the identity by a homotopy that extends to the one-point compactifications.
3. **Stable sets.** Every game $G\in\mathcal{G}$ has a stable set of equilibria, and it has one contained in a single connected component of its set of mixed Nash equilibria.

## Depends on

- [Mixed Nash equilibrium](../nash-s-theorem/is-mixed-nash.md)
- [Stable set of equilibria](stable-set-of-equilibria.md)

## Proof depends on

- [Nash's theorem](../nash-s-theorem/exists-is-mixed-nash.md)

## Expansion

- Characterize best replies by the nearest-point retraction: $\sigma_i$ is a best reply to $\sigma_{-i}$ exactly when $\sigma_i$ is the nearest point of $\Delta(S_i)$ to $\sigma_i+G_i(\cdot,\sigma_{-i})$, and that nearest point is given by the formula in item 1.
- Verify that the two maps in the homeomorphism statement are continuous and mutually inverse, using the decomposition $G_i(s_i,\sigma_{-i})=g_i(s_i)+\tilde G_i(s_i,\sigma_{-i})$.
- Properness: $z-g$ is bounded on the part of $\mathcal{G}$ over any bounded set of $\tilde G$, and $\tilde G$ is preserved, so $\lVert q_t(\tilde G,z)\rVert\to\infty$ uniformly in $t$ as $\lVert(\tilde G,z)\rVert\to\infty$.
- Stable sets: perturbed games have equilibria; use the structure theorem to find a connected component of the equilibrium set that every small perturbation approaches, and refine it to a minimal closed set by Zorn's lemma.

## Sources

- Elon Kohlberg and Jean-François Mertens, "On the Strategic Stability of Equilibria", *Econometrica* 54(5):1003–1037, 1986, [doi:10.2307/1912320](https://doi.org/10.2307/1912320): Section 3.2, Theorem 1 and its proof, pp. 1021–1022 (items 1 and 2); Section 3.5, p. 1027 (item 3).
