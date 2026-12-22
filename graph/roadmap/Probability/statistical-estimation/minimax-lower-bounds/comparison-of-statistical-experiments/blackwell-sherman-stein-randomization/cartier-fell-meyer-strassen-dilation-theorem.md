# Cartier–Fell–Meyer–Strassen dilation theorem

For Borel probability measures $\mu$ and $\nu$ on a compact convex subset $K \subset \mathbb{R}^k$, $\mu$ dominates $\nu$ in the convex order ($\int_K \phi\,d\mu \ge \int_K \phi\,d\nu$ for all continuous convex $\phi$) if and only if $\mu = D\nu$ for a Markov dilation $D$ on $K$.

Let $K \subset \mathbb{R}^k$ ($k \ge 1$) be a nonempty compact convex set with its Borel $\sigma$-algebra $\mathcal{B}(K)$, and let $\mu, \nu$ be Borel probability measures on $K$. Then the following two conditions are equivalent:

1. $\mu \succeq_{\mathrm{cx}} \nu$, i.e. $\int_K \phi(z)\,\mu(dz) \ge \int_K \phi(z)\,\nu(dz)$ for every continuous convex function $\phi : K \to \mathbb{R}$ (equivalently $\int_K \psi\,d\mu \le \int_K \psi\,d\nu$ for every continuous concave $\psi : K \to \mathbb{R}$).
2. There exists a Markov dilation $D : K \times \mathcal{B}(K) \to [0, 1]$ on $K$ (satisfying $\int_K w\,D(z, dw) = z$ for all $z \in K$) such that $\mu = D\nu$, equivalently there exists a coupling $(X, Y)$ on $K \times K$ with marginals $X \sim \nu$, $Y \sim \mu$, and $\mathbb{E}[Y \mid X] = X$ almost surely.

## Proof sketch

For $(2) \implies (1)$, if $\mu = D\nu$ with $\int_K w\,D(z, dw) = z$, then for any continuous convex $\phi : K \to \mathbb{R}$, Jensen's inequality gives $\int_K \phi(w)\,D(z, dw) \ge \phi(z)$ for every $z \in K$, and integrating against $\nu(dz)$ yields $\int_K \phi\,d\mu \ge \int_K \phi\,d\nu$.

For $(1) \implies (2)$, follow Strassen's sublinear-functional proof. For any $g \in C(K)$, let $\hat{g}(z) = \inf\{h(z) : h \text{ continuous affine on } K,\; h \ge g\}$ be its upper concave envelope, which is upper semicontinuous and concave. Because $\mu \succeq_{\mathrm{cx}} \nu$ gives $\int_K \psi\,d\mu \le \int_K \psi\,d\nu$ for every continuous concave $\psi$ (and hence by monotone limits for every upper semicontinuous concave $\hat{g}$), every $g \in C(K)$ satisfies $\int_K g\,d\mu \le \int_K \hat{g}\,d\mu \le \int_K \hat{g}\,d\nu$. Define on $C(K \times K)$ the sublinear functional $p(F) = \int_K \widehat{F_z}(z)\,\nu(dz)$, where $\widehat{F_z}$ is the upper concave envelope of $w \mapsto F(z, w)$ on $K$. On the subspace of functions $F(z, w) = f(z) + g(w)$, the linear functional $\Lambda_0(f \oplus g) = \int_K f\,d\nu + \int_K g\,d\mu$ satisfies $\Lambda_0(f \oplus g) \le \int_K (f(z) + \hat{g}(z))\,\nu(dz) = p(f \oplus g)$. Extending $\Lambda_0$ to a linear functional $\Lambda \le p$ on $C(K \times K)$ via Hahn–Banach produces a positive Radon probability measure $\gamma$ on $K \times K$ with marginals $\nu$ and $\mu$ satisfying $\int_{K \times K} \alpha(z) \ell(w)\,\gamma(dz, dw) = \int_K \alpha(z) \ell(z)\,\nu(dz)$ for all nonnegative $\alpha \in C(K)$ and affine $\ell$. Disintegrating $\gamma$ with respect to its first marginal $\nu$ on the compact metric space $K$ yields a Markov kernel $D$ with $\mu = D\nu$ and $\int_K w\,D(z, dw) = z$ for $\nu$-a.e. $z$; setting $D(z, \cdot) = \delta_z$ on the $\nu$-null exception set gives a Markov dilation everywhere on $K$.

## Depends on

- [Markov dilation and concave-functional ordering](../../../../correlation-inequalities/markov-dilation/dilation-notions.md)

## Proof depends on

- [Markov dilation and concave-functional ordering](../../../../correlation-inequalities/markov-dilation/dilation-notions.md)
- [The convex order through concave functions, and its barycenters](../../../../correlation-inequalities/markov-dilation/convex-order-ge-iff-and-integral-eq.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)
- [Existence of regular conditional distributions (kernel form)](../../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Sources

- P. Cartier, J. M. G. Fell, and P.-A. Meyer, "Comparaison des mesures portées par un ensemble convexe compact", *Bulletin de la Société Mathématique de France* 92 (1964), 435–445, [DOI:10.24033/bsmf.1615](https://doi.org/10.24033/bsmf.1615).
- V. Strassen, "The existence of probability measures with given marginals", *Annals of Mathematical Statistics* 36(2) (1965), 423–439, Theorem 2, [DOI:10.1214/aoms/1177700153](https://doi.org/10.1214/aoms/1177700153).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 2.2.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
