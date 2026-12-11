# Axiomatic characterization of multipoint Brownian multiplicative chaos

Fix $a\in(0,2)$. A nice domain here is a bounded simply connected planar domain with boundary a finite union of analytic curves, and a nice boundary point is one where the boundary is locally an analytic curve. Let $\mathcal S$ consist of nonempty finite sets of triples $S=\{(D_i,x_i,z_i):1\le i\le r\}$, where $D_i$ is nice, $x_i\in D_i$, and the $z_i\in\partial D_i$ are pairwise distinct nice boundary points. For each triple use standard Brownian motion from $x_i$ conditioned to exit $D_i$ at $z_i$; distinct triples used jointly have independent paths, and repeated triples use the same path.

For $S\in\mathcal S$, let $\mathcal M^a_S$ be the multipoint chaos of §1.2. In its approximating mass on a Borel set $A$, integrate over $A$ the indicator that every circle local time $L_{u,\varepsilon}^{(i)}$ is positive and that their sum is at least $2a\varepsilon|\log\varepsilon|^2$, and multiply by $|\log\varepsilon|\,\varepsilon^{-a}$. Here $L_{u,\varepsilon}^{(i)}$ is the circle local time up to exit of the $i$th path, zero if the disk of radius $\varepsilon$ about $u$ is not contained in $D_i$. Take the weak limit in probability of these approximations, with the shared-path coupling for finite collections of indices $S$.

For a triple $(D,x,z)$ and $c>0$, set $\psi_{D,x,z,c}(u)=R_D(u)^cG_D(x,u)H_D(u,z)/H_D(x,z)$ for $u\in D$ and zero outside $D$. Here $R_D$ and $G_D$ have the conformal-radius and unit-log Green-function conventions, and $H_D$ is the Poisson kernel for arclength at $z$. Set $E(a,r)=\{(a_1,\ldots,a_r)\in(0,a]^r:\sum_i a_i=a\}$ with integration in its first $r-1$ coordinates (evaluation at $a$ when $r=1$).

The process $(\mathcal M^a_S)_{S\in\mathcal S}$ is unique in law among processes $(m_S)_{S\in\mathcal S}$ of finite Borel measures satisfying all four properties:

1. **Mean:** For every $S$ as above and Borel $A\subseteq\mathbb C$,

    $$\mathbb E[m_S(A)]=\int_A\!du\int_{E(a,r)}\prod_{i=1}^r\psi_{D_i,x_i,z_i,a_i}(u)\,da_1\cdots da_{r-1}.$$

2. **Spatial Markov property:** For a triple $s=(D,x_0,z)\in S$ and a nice subdomain $U\subset D$ containing $x_0$, sample $Y$ with the exit law from $U$ of the path from $x_0$ conditioned to exit $D$ at $z$. The joint law for the nonempty subcollections $S'\subseteq S$ is unchanged by the following replacement. If $s\notin S'$, keep $m_{S'}$. Otherwise put $T=S'\setminus\{s\}$, $s_1=(U,x_0,Y)$ and $s_2=(D,Y,z)$, and replace $m_{S'}$ by

    $$m_{T\cup\{s_1\}}+m_{T\cup\{s_2\}}+m_{T\cup\{s_1,s_2\}}.$$

    The same $Y$ and the joint family at these indices are used throughout this replacement.

3. **Independence:** $m_S$ and $m_{S'}$ are independent for disjoint index sets $S,S'$.
4. **Nonatomicity:** For each $S$, almost surely $m_S(\{u\})=0$ simultaneously for all $u\in\mathbb C$.

## Depends on

- [Jego’s Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Identification of the exit-conditioned Brownian chaos measures](jego-exit-conditioned-chaos-identification.md) (single-path conditioning and Poisson kernel)
- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md) (Green-function and conformal-radius normalizations)

## Proof depends on

None.

## Expansion

Record the strong Markov property for the stopped, exit-conditioned planar paths and the multipoint convergence, additivity and disintegration in Propositions 1.1–1.3, which yield the four properties. For uniqueness, record the thin-strip splitting and conditional-mean martingale approximation of §2, including Lemma 2.2 and the error estimate under the four axioms. Neither only the one-path Markov property nor only the first moment is the stated characterization.

## Sources

- A. Jego, *Characterisation of planar Brownian multiplicative chaos*, Comm. Math. Phys. 399 (2023), 971–1019, [Springer](https://doi.org/10.1007/s00220-022-04570-z); locators in the [author version](https://arxiv.org/abs/1909.05067v3), §§1.2–1.3, (1.3)–(1.7), Proposition 1.1, (P1)–(P4) and Theorem 1.2, pp. 5–7; §2, Lemma 2.2 and the uniqueness proof. Theorem 1.1 of that paper is the discrete random-walk limit, not this characterization.
