# Axiomatic characterization of multipoint Brownian multiplicative chaos

Fix $a\in(0,2)$ and use the [multipoint Brownian chaos family](jego-multipoint-brownian-chaos-convergence.md) $(\mathcal M^a_S)_{S\in\mathcal S}$. An index $S=\{(D_i,x_i,z_i):1\le i\le r\}$ is a nonempty finite set of nice-domain, start and exit triples with pairwise distinct exit points, with the conditional Brownian path laws and shared-path convention of that construction.

For a triple $(D,x,z)$ and $c>0$, set $\psi_{D,x,z,c}(u)=R_D(u)^cG_D(x,u)H_D(u,z)/H_D(x,z)$ for $u\in D$ and zero outside $D$. Here $R_D$ and $G_D$ have the conformal-radius and unit-log Green-function conventions, and $H_D$ is the Poisson kernel for arclength at $z$. In the mean axiom, $du$ is planar Lebesgue area and the simplex measure is Lebesgue measure in the indicated coordinates. Set $E(a,r)=\{(a_1,\ldots,a_r)\in(0,a]^r:\sum_i a_i=a\}$ with integration in its first $r-1$ coordinates (evaluation at $a$ when $r=1$).

The process $(\mathcal M^a_S)_{S\in\mathcal S}$ satisfies the following four properties and is unique in law among processes $(m_S)_{S\in\mathcal S}$ of finite Borel measures that satisfy them:

1. **Mean:** For every $S$ as above and Borel $A\subseteq\mathbb C$,

    $$\mathbb E[m_S(A)]=\int_A\!du\int_{E(a,r)}\prod_{i=1}^r\psi_{D_i,x_i,z_i,a_i}(u)\,da_1\cdots da_{r-1}.$$

2. **Spatial Markov property:** For $s=(D,x_0,z)\in S$, cut at the first exit from a nice subdomain $U\subset D$ containing $x_0$, and let $Y$ have that exit-location law under $\mathbb P_D^{x_0,z}$. Take cuts for which the first piece has a nice exit and the nonempty pieces give indices in $\mathcal S$ in every replacement below, almost surely.

    For each such cut there must exist a joint sample of measure-valued summands together with $Y$, with a conditional probability kernel $K(y,\cdot)$ for the sample given $Y=y$. This means $K(y,\cdot)$ is a probability law on tuples of finite Borel measures (using the weak-topology Borel σ-algebra) and $y\mapsto K(y,E)$ is measurable for every Borel set of tuples $E$. For almost every $y$ under the law of $Y$, $K(y,\cdot)$ must be the following **joint** law at the fixed indices determined by $y$:

    - For each nonempty $S'\subseteq S$ not containing $s$, retain the component $m_{S'}$.
    - For $s\in S'$, write $T=S'\setminus\{s\}$ and $s_1=(U,x_0,y)$. If $y\in D$, set $s_2=(D,y,z)$ and use the three components at $T\cup\{s_1\}$, $T\cup\{s_2\}$ and $T\cup\{s_1,s_2\}$, whose sum is the replacement of $m_{S'}$.
    - If $y=z$ is the terminal exit, the continuation is empty. For $s\in S'$ only $m_{T\cup\{s_1\}}$ remains; no index with start $z$ is used.

    Use a tuple with three measure slots for each nonempty $S'\subseteq S$, filled in the order stated and with zero measures in the unused slots. Those zeros are not evaluations of the family at extra indices. All the non-padding components use the candidate family's law at the union of the indicated indices, with the same draw for repeated indices. Summing the slots for each $S'$ must give a tuple with the law of $(m_{S'})_{\varnothing\ne S'\subseteq S}$.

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
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Weak convergence of the multipoint Brownian chaos approximations](jego-multipoint-brownian-chaos-convergence.md)

## Expansion

State the strong Markov property for the stopped, exit-conditioned planar paths and the additivity and disintegration in Proposition 1.3, together with the moment and dimension bounds of Proposition 1.2(iv)–(v). Record the thin-strip splitting and conditional-mean martingale approximation of §2, including the admissibility of the stopped pieces and the conditional joint law in (2.4)–(2.5), Lemma 2.2, and the error estimate under the four axioms. Neither only the one-path Markov property nor only the first moment is the stated characterization.

## Sources

- A. Jego, *Characterisation of planar Brownian multiplicative chaos*, Comm. Math. Phys. 399 (2023), 971–1019, [Springer](https://doi.org/10.1007/s00220-022-04570-z); locators in the [author version](https://arxiv.org/abs/1909.05067v3), §§1.2–1.3, (1.3)–(1.7), Proposition 1.1, (P1)–(P4) and Theorem 1.2, pp. 5–7; §2, (2.1) and the stopped-path split, pp. 12–13, including the case of an empty terminal continuation; (2.4)–(2.5) and the existence of the process with the given conditional joint law, pp. 14–15; Lemma 2.2 and the uniqueness proof. Theorem 1.1 of that paper is the discrete random-walk limit, not this characterization.
