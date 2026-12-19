# Dawson-Gärtner projective limit theorem

A large deviation principle on a projective limit space follows from large deviation principles for all its finite-level projections, with the rate given by the supremum of the projected rates.

**Theorem (Dawson and Gärtner).** Let $(J,\le)$ be a partially ordered right-filtering index set, let $(\mathcal Y_j)_{j\in J}$ be Hausdorff topological spaces with continuous maps $p_{ij}:\mathcal Y_j\to\mathcal Y_i$ for $i\le j$ satisfying $p_{ik}=p_{ij}\circ p_{jk}$, and let $\mathcal X=\varprojlim\mathcal Y_j$ with the projective limit topology and canonical projections $p_j:\mathcal X\to\mathcal Y_j$. Let $(\mu_\varepsilon)_{\varepsilon>0}$ be probability measures on $\mathcal X$. If for every $j\in J$ the image measures $\mu_\varepsilon\circ p_j^{-1}$ satisfy a large deviation principle on $\mathcal Y_j$ with good rate function $I_j$, then $(\mu_\varepsilon)$ satisfies a large deviation principle on $\mathcal X$ with the good rate function

$$
I(x)=\sup_{j\in J}I_j\big(p_j(x)\big),\qquad x\in\mathcal X .
$$

## Expansion

The lower bound is immediate: open sets of $\mathcal X$ are unions of cylinder sets $p_j^{-1}(U)$, and the lower bound for $p_j^{-1}(U)$ follows from that on $\mathcal Y_j$ with $I_j(p_j(x))\le I(x)$. For the upper bound one shows that the level sets $\{I\le\alpha\}$ are projective limits of compact sets, hence compact, and that for a closed set $F$, $\inf_FI=\sup_j\inf_{\overline{p_j(F)}}I_j$ via a compactness argument; this gives the upper bound from the finite-level ones. Pages needed: projective limits of topological spaces and the infimum identity on closed sets.

## Depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)

## Proof depends on

- [Large deviation principle for a sequence of measures](../large-deviation-principle/satisfies-ldp.md)
- [Contraction principle](../contraction-principle/satisfies-ldp-map.md)

## Sources

- D. A. Dawson and J. Gärtner, Large deviations from the McKean-Vlasov limit for weakly interacting diffusions, Stochastics 20(4) (1987), 247-308, projective limit theorem, <https://doi.org/10.1080/17442508708833446>
- A. Dembo and O. Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Applications of Mathematics 38, Springer (1998), Chapter 4 (General Principles), Theorem 4.6.1, <https://doi.org/10.1007/978-1-4612-5320-4>
