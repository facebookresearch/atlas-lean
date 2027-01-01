# Mixed coefficient of the two-parameter commutator

**Lemma (Narváez Macarro–Tirado Hernández, proof of Corollary 3.7).** Let $k$ be a commutative ring and $A$ a commutative $k$-algebra. Let $D,E$ be Hasse–Schmidt derivations on $A$ over $k$ of a common length $m$, with $m$ a positive integer or $\infty$. Denote their inverses under Hasse–Schmidt composition by $D^*$ and $E^*$. The bivariate Hasse–Schmidt derivation

$$
F=(D\boxtimes E)\circ(D^*\boxtimes E^*)
$$

satisfies $F_{(0,1)}=0$ and $F_{(1,1)}=D_1\circ E_1-E_1\circ D_1$.

For bivariate Hasse–Schmidt derivations $U,V$ indexed by the same square $\{0,\ldots,m\}^2$ (or by all nonnegative pairs when $m=\infty$), composition is given at each bidegree $(i,j)$ in that index set by

$$
(U\circ V)_{(i,j)}=\sum_{r=0}^{i}\sum_{s=0}^{j}U_{(r,s)}\circ V_{(i-r,j-s)},
$$

where the compositions on the right are compositions of maps $A\to A$. The first coefficients of the univariate inverses are $(D^*)_1=-D_1$ and $(E^*)_1=-E_1$. The coefficient of bidegree $(0,1)$ is $E_1+(E^*)_1=0$. The four splits of bidegree $(1,1)$ in the composition law give

$$
F_{(1,1)}=D_1\circ E_1+D_1\circ(E^*)_1+E_1\circ(D^*)_1+(D^*)_1\circ(E^*)_1.
$$

Substituting the inverse coefficients gives the stated sign of the bracket.

## Depends on

- [External product of Hasse–Schmidt derivations](external-product-of-hasse-schmidt-derivations.md)
- [Series maps and the group law for higher derivations](../hasse-schmidt-integrability-and-leaps/composition.md)

## Sources

- Luis Narváez Macarro and María de la Paz Tirado Hernández, *On the bracket of integrable derivations*, *Journal of Algebra* **574** (2021), 70–91. DOI: `10.1016/j.jalgebra.2021.01.014`. [arXiv:1912.11635v2](https://arxiv.org/pdf/1912.11635v2), Definition 1.4 and the composition law following it, p. 3; proof of Corollary 3.7, p. 12.
