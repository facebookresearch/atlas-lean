# Baldi's theorem on exposed points

In a locally convex space, exponential tightness and the existence of a limiting scaled cumulant generating function give the large deviation upper bound, and the lower bound on open sets intersected with the exposed points of the Legendre transform.

**Theorem (Baldi).** Let $\mathcal X$ be a locally convex Hausdorff topological vector space with topological dual $\mathcal X^*$, and let $(\mu_\varepsilon)_{\varepsilon>0}$ be an exponentially tight family of Borel probability measures on $\mathcal X$. Suppose that for every $\lambda\in\mathcal X^*$ the limit

$$
\Lambda(\lambda)=\lim_{\varepsilon\to0}\varepsilon\log\int_{\mathcal X}e^{\langle\lambda,x\rangle/\varepsilon}\,\mu_\varepsilon(dx)
$$

exists and is finite, and let $\Lambda^*(x)=\sup_{\lambda\in\mathcal X^*}(\langle\lambda,x\rangle-\Lambda(\lambda))$. Then $\Lambda^*$ is a good convex rate function, $\limsup_{\varepsilon\to0}\varepsilon\log\mu_\varepsilon(F)\le-\inf_F\Lambda^*$ for every closed $F$, and

$$
\liminf_{\varepsilon\to0}\varepsilon\log\mu_\varepsilon(G)\ge-\inf_{G\cap\mathcal F}\Lambda^*
$$

for every open $G$, where $\mathcal F$ is the set of exposed points $y$ of $\Lambda^*$ having an exposing hyperplane $\eta\in\mathcal X^*$ with $\Lambda(\gamma\eta)<\infty$ for some $\gamma>1$. If $\inf_{G\cap\mathcal F}\Lambda^*=\inf_G\Lambda^*$ for all open $G$, a full large deviation principle with rate $\Lambda^*$ holds.

## Expansion

The upper bound for compact sets follows from Chebyshev's exponential inequality with optimized $\lambda$ and a finite covering argument; exponential tightness extends it to closed sets. For the lower bound at an exposed point $y$ with exposing hyperplane $\eta$, one tilts $\mu_\varepsilon$ by $e^{\langle\eta,x\rangle/\varepsilon}$ and applies the upper bound to the tilted family, which concentrates at $y$ because $y$ is exposed. Pages needed: the exposed-point concept and the tilting lemma.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Legendre transform](../legendre-transform/legendre-transform.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Legendre transform](../legendre-transform/legendre-transform.md)
- [Gärtner–Ellis theorem (differentiable case)](../satisfies-ldp-of-tendsto-scaled-cgf.md)

## Sources

- P. Baldi, Large deviations and stochastic homogenization, Annali di Matematica Pura ed Applicata 151 (1988), 161-177, main theorem, <https://doi.org/10.1007/BF01762793>
- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 4 (General Principles), Theorem 4.5.20, <https://doi.org/10.1007/978-1-4612-5320-4>
