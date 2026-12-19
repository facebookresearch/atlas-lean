# External product of Hasse–Schmidt derivations

**Definition (Narváez Macarro–Tirado Hernández, Introduction and Definition 1.4).** Let $k$ be a commutative ring and $A$ a commutative $k$-algebra. For a positive integer $m$, write $I_m=\{0,\ldots,m\}$, and write $I_\infty=\{0,1,2,\ldots\}$. Let $D=(D_i)_{i\in I_m}$ and $E=(E_j)_{j\in I_m}$ be univariate Hasse–Schmidt derivations of $A$ over $k$ of the same length $m$, with $m$ finite or $\infty$. Their external product $D\boxtimes E$ is the bivariate Hasse–Schmidt derivation with coefficients

$$
(D\boxtimes E)_{(i,j)}=D_i\circ E_j\qquad ((i,j)\in I_m\times I_m).
$$

Here $i$ and $j$ record degrees in two separate variables, and composition applies $E_j$ first. Writing $U=D\boxtimes E$, each $U_{(i,j)}:A\to A$ is $k$-linear and $U_{(0,0)}=\mathrm{id}_A$. The bivariate product identity is

$$
U_{(i,j)}(ab)=\sum_{r=0}^{i}\sum_{s=0}^{j}U_{(r,s)}(a)U_{(i-r,j-s)}(b)\qquad(a,b\in A).
$$

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](../hasse-schmidt-integrability-and-leaps/higher-derivations.md)

## Sources

- Luis Narváez Macarro and María de la Paz Tirado Hernández, *On the bracket of integrable derivations*, *Journal of Algebra* **574** (2021), 70–91. DOI: `10.1016/j.jalgebra.2021.01.014`. [arXiv:1912.11635v2](https://arxiv.org/pdf/1912.11635v2), Introduction, pp. 1–2 (external product); Definition 1.4, p. 3 (bivariate coefficient identity); proof of Corollary 3.7, p. 12 (finite square and infinite index sets).
