# A transport metric on finite measures with finite first moment

On the set $\mathcal M$ of the page on [convex order for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md), let $W(\nu, \hat\nu) = \infty$ if $\nu(\mathbb R) \ne \hat\nu(\mathbb R)$ and otherwise $W(\nu, \hat\nu) = \sup_f |\int f\,d\nu - \int f\,d\hat\nu|$ over all $1$-Lipschitz $f : \mathbb R \to \mathbb R$. Then $W$ is a metric with values in $[0, \infty]$; on the measures of a fixed mass $k > 0$ it induces the weak topology with convergence of first moments; and for $\nu(\mathbb R) = \hat\nu(\mathbb R)$,

$$W(\nu, \hat\nu) = \|G_\nu - G_{\hat\nu}\|_{L^1([0, \nu(\mathbb R)])},$$

with $G$ the quantile functions.

## Depends on

- [Convex order and martingale transport plans for finite measures](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-of-finite-measures.md)

## Proof depends on

- [Wasserstein distance](../../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich–Rubinstein formula](../../wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Triangle inequality for the Wasserstein distance](../../wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [The Wasserstein distance separates probability measures](../../wasserstein-distances/wasserstein-distance/eq-of-wasserstein-eq-zero.md)
- [The Wasserstein distance metrizes weak convergence in $P_p$](../../wasserstein-distances/wasserstein-convergence/tendsto-wasserstein-iff.md)

## Proof

The metric and topology claims. For $\nu(\mathbb R) = \hat\nu(\mathbb R) = k > 0$, $W(\nu, \hat\nu) = k \sup_f |\int f\,d(\nu/k) - \int f\,d(\hat\nu/k)|$, and since $-f$ is $1$-Lipschitz with $f$, the absolute value can be dropped; by the Kantorovich–Rubinstein formula this is $k\, W_1(\nu/k, \hat\nu/k)$, the $1$-Wasserstein distance of the normalized probability measures, which have finite first moments. Symmetry is immediate from the definition. The triangle inequality and separation of points for $W_1$ give them for $W$ on each mass level, and between different masses $W = \infty$, so the triangle inequality holds in $[0, \infty]$; $W(0, 0) = 0$. On the measures of mass $k$, $W$-convergence is $W_1$-convergence of the normalized measures, which by the linked metrization theorem with $p = 1$ is weak convergence together with convergence of first moments, the topology of $\mathcal M$ restricted to mass $k$.

The $L^1$ formulas. Let $\nu(\mathbb R) = \hat\nu(\mathbb R) = k > 0$, write $F, \hat F$ for the distribution functions and $G, \hat G$ for the quantile functions on $]0, k]$. For $u \in\, ]0, k]$ and $x \in \mathbb R$, $G(u) \le x$ exactly when $u \le F(x)$. Hence the set of $(x, u)$ with $G(u) \le x < \hat G(u)$ equals the set with $\hat F(x) < u \le F(x)$, and symmetrically, and Fubini's theorem applied to the region between the two graphs gives

$$\int_0^k |G(u) - \hat G(u)|\,du = \int_{\mathbb R} |F(x) - \hat F(x)|\,dx.$$

 For $1$-Lipschitz $f$, since $\nu$ and $\hat\nu$ are the images of Lebesgue measure on $]0, k]$ under $G$ and $\hat G$,

$$\int f\,d\nu - \int f\,d\hat\nu = \int_0^k (f(G(u)) - f(\hat G(u)))\,du \le \int_0^k |G - \hat G|\,du,$$

 so $W(\nu, \hat\nu) \le \|G - \hat G\|_{L^1}$. Conversely let $s = \operatorname{sign}(\hat F - F)$ and $f(x) = \int_0^x s(t)\,dt$, which is $1$-Lipschitz. By Fubini's theorem, justified by the finite first moments,

$$\int f\,d\nu = \int_0^\infty s(t)\,\nu(]t, \infty[)\,dt - \int_{-\infty}^0 s(t)\,\nu(]-\infty, t])\,dt,$$

 and the same for $\hat\nu$; since $\nu(]t, \infty[) - \hat\nu(]t, \infty[) = \hat F(t) - F(t)$ and $-(\nu(]-\infty, t]) - \hat\nu(]-\infty, t])) = \hat F(t) - F(t)$, this gives

$$\int f\,d\nu - \int f\,d\hat\nu = \int s(t)(\hat F(t) - F(t))\,dt = \|F - \hat F\|_{L^1}.$$

 So

$$\|F - \hat F\|_{L^1} \le W(\nu, \hat\nu) \le \|G - \hat G\|_{L^1} = \|F - \hat F\|_{L^1}.$$

For $k = 0$ all three quantities vanish.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Proposition 4.9 and the two relations after it.
- S. Bobkov and M. Ledoux, *One-Dimensional Empirical Measures, Order Statistics, and Kantorovich Transport Distances*, Memoirs of the American Mathematical Society 261(1259), 2019, read from the copy dated December 19, 2016 that the second author links for this memoir on his books page <https://perso.math.univ-toulouse.fr/ledoux/books/>: Theorem 2.10 with $p = 1$ and its proof in Appendix A.1 after Lemma A.5, through Lemma 4.2, for probability measures; measures of mass $k > 0$ by normalization.
