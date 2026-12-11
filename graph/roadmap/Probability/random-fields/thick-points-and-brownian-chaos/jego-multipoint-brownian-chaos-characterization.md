# Axiomatic characterization of multipoint Brownian multiplicative chaos

Fix $a\in(0,2)$ and use the [multipoint Brownian chaos family](jego-multipoint-brownian-chaos-convergence.md) $(\mathcal M^a_S)_{S\in\mathcal S}$. An index $S=\{(D_i,x_i,z_i):1\le i\le r\}$ is a nonempty finite set of nice-domain, start and exit triples with pairwise distinct exit points, with the conditional Brownian path laws and shared-path convention of that construction.

For a triple $(D,x,z)$ and $c>0$, set $\psi_{D,x,z,c}(u)=R_D(u)^cG_D(x,u)H_D(u,z)/H_D(x,z)$ for $u\in D$ and zero outside $D$. Here $R_D$ and $G_D$ have the conformal-radius and unit-log Green-function conventions, and $H_D$ is the Poisson kernel for arclength at $z$. In the mean axiom, $du$ is planar Lebesgue area and the simplex measure is Lebesgue measure in the indicated coordinates. Set $E(a,r)=\{(a_1,\ldots,a_r)\in(0,a]^r:\sum_i a_i=a\}$ with integration in its first $r-1$ coordinates (evaluation at $a$ when $r=1$).

The process $(\mathcal M^a_S)_{S\in\mathcal S}$ is unique in law among processes $(m_S)_{S\in\mathcal S}$ of finite Borel measures satisfying all four properties:

1. **Mean:** For every $S$ as above and Borel $A\subseteq\mathbb C$,

    $$\mathbb E[m_S(A)]=\int_A\!du\int_{E(a,r)}\prod_{i=1}^r\psi_{D_i,x_i,z_i,a_i}(u)\,da_1\cdots da_{r-1}.$$

2. **Spatial Markov property:** For $s=(D,x_0,z)\in S$, cut at the first exit from a nice subdomain $U\subset D$ containing $x_0$. Take the exit location $Y$ from the stopped path with law $\mathbb P_D^{x_0,z}$. Use cuts for which the first piece has a nice exit and the nonempty pieces give indices in $\mathcal S$ in every replacement below, almost surely. Conditional on $Y$, sample a single joint family at the finitely many indices required for the replacement below. Its law is the candidate family's joint law at those fixed indices. The law of the resulting tuple, over the nonempty subcollections $S'\subseteq S$, is the law of $(m_{S'})_{\varnothing\ne S'\subseteq S}$.

    If $s\notin S'$, retain $m_{S'}$ in the sample. If $s\in S'$, put $T=S'\setminus\{s\}$ and $s_1=(U,x_0,Y)$. For an interior cut $Y\in D$, put $s_2=(D,Y,z)$ and use

    $$
    m_{T\cup\{s_1\}}+m_{T\cup\{s_2\}}+m_{T\cup\{s_1,s_2\}}.
    $$

    If $Y=z$ is the terminal exit, the continuation is empty; use only $m_{T\cup\{s_1\}}$ and do not form a triple with start $z$ in $D$. Use the same $Y$ and the same joint sample throughout the replacement.

3. **Independence:** $m_S$ and $m_{S'}$ are independent for disjoint index sets $S,S'$.
4. **Nonatomicity:** For each $S$, almost surely $m_S(\{u\})=0$ simultaneously for all $u\in\mathbb C$.

## Depends on

- [Weak convergence of the multipoint Brownian chaos approximations](jego-multipoint-brownian-chaos-convergence.md)
- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md) (Green-function and conformal-radius normalizations)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Regular conditional distribution](../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Weak convergence of the multipoint Brownian chaos approximations](jego-multipoint-brownian-chaos-convergence.md)

## Expansion

State the strong Markov property for the stopped, exit-conditioned planar paths and the additivity and disintegration in Proposition 1.3, together with the moment and dimension bounds of Proposition 1.2(iv)–(v). Record the thin-strip splitting and conditional-mean martingale approximation of §2, including the admissibility of the stopped pieces and the conditional joint law in (2.4)–(2.5), Lemma 2.2, and the error estimate under the four axioms. Neither only the one-path Markov property nor only the first moment is the stated characterization.

## Sources

- A. Jego, *Characterisation of planar Brownian multiplicative chaos*, Comm. Math. Phys. 399 (2023), 971–1019, [Springer](https://doi.org/10.1007/s00220-022-04570-z); locators in the [author version](https://arxiv.org/abs/1909.05067v3), §§1.2–1.3, (1.3)–(1.7), Proposition 1.1, (P1)–(P4) and Theorem 1.2, pp. 5–7; §2, (2.1) and the stopped-path split, pp. 12–13, including the case of an empty terminal continuation; (2.4)–(2.5) and the conditional family, pp. 14–15; Lemma 2.2 and the uniqueness proof. Theorem 1.1 of that paper is the discrete random-walk limit, not this characterization.
