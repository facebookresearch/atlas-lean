# Ordered factorization by bivariate directions

**Theorem (Narváez Macarro–Tirado Hernández, Corollary 3.5, square case).** Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $m$ a positive integer or $\infty$. Set $\Delta=\{0,\ldots,m\}^2$ when $m$ is finite and let $\Delta$ be the set of all pairs of nonnegative integers otherwise. A bivariate Hasse–Schmidt derivation on $A$ over $k$ indexed by $\Delta$ is a family $U=(U_{(i,j)})_{(i,j)\in\Delta}$ of $k$-linear maps $A\to A$ with $U_{(0,0)}=\mathrm{id}_A$ and

$$
U_{(i,j)}(ab)=\sum_{r=0}^{i}\sum_{s=0}^{j}U_{(r,s)}(a)U_{(i-r,j-s)}(b)\qquad ((i,j)\in\Delta,\ a,b\in A).
$$

For two such families $U,V$, the bivariate composition law is

$$
(U\circ V)_{(i,j)}=\sum_{r=0}^{i}\sum_{s=0}^{j}U_{(r,s)}\circ V_{(i-r,j-s)}\qquad ((i,j)\in\Delta),
$$

where the right-hand side uses composition of maps $A\to A$.

A direction is a nonzero pair $\beta=(\beta_1,\beta_2)\in\Delta$ with $\gcd(\beta_1,\beta_2)=1$. For directions $\beta$ and $\gamma=(\gamma_1,\gamma_2)$, put $\beta\prec\gamma$ when $\gamma_2\beta_1<\gamma_1\beta_2$. Let $m_\beta$ be the largest nonnegative integer $r$ for which $r\beta\in\Delta$, or $\infty$ if all nonnegative multiples occur. For each bivariate Hasse–Schmidt derivation $U$ indexed by $\Delta$, there is a unique family of univariate Hasse–Schmidt derivations $H^\beta$ of lengths $m_\beta$ whose substituted factors give $U$ under composition, with the factors written from left to right in increasing order of direction. The substitution for direction $\beta$ sends the univariate parameter $u$ to $x^{\beta_1}y^{\beta_2}$, where $x,y$ are the two bivariate parameters. In that factor the coefficient at $r\beta$ is $H^\beta_r$ for $0\le r\le m_\beta$ (all nonnegative integers $r$ if $m_\beta=\infty$), and the coefficient at every other bidegree in $\Delta$ is zero.

For infinite $m$, the ordered composition is read on each finite downward-closed set of bidegrees, meaning that the set contains every coordinatewise smaller pair of each of its elements. Only finitely many directions contribute there. Uniqueness of the finite factorizations makes the factors agree on overlaps, giving one sequence for each direction rather than independently chosen finite sequences.

For the diagonal direction $(1,1)$, the length is $m_{(1,1)}=m$. Restrict the composition to $\{0,1\}^2$. Only the factors for $(0,1)\prec(1,1)\prec(1,0)$ can contribute nonzero coefficients away from $(0,0)$. The only contribution to bidegree $(1,1)$ using two positive bidegrees comes from the vertical and horizontal factors, in that order. The composition law therefore gives

$$
\begin{aligned}
U_{(0,1)} &= H^{(0,1)}_1,\\
U_{(1,0)} &= H^{(1,0)}_1,\\
U_{(1,1)} &= H^{(1,1)}_1+H^{(0,1)}_1\circ H^{(1,0)}_1.
\end{aligned}
$$

Thus if $U_{(0,1)}=0$, the extra term vanishes and $H^{(1,1)}_1=U_{(1,1)}$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](../hasse-schmidt-integrability-and-leaps/higher-derivations.md)
- [Series maps and the group law for higher derivations](../hasse-schmidt-integrability-and-leaps/composition.md)

## Sources

- Luis Narváez Macarro and María de la Paz Tirado Hernández, *On the bracket of integrable derivations*, *Journal of Algebra* **574** (2021), 70–91. DOI: `10.1016/j.jalgebra.2021.01.014`. [arXiv:1912.11635v2](https://arxiv.org/pdf/1912.11635v2), Definitions 1.2–1.4 and the composition law following Definition 1.4, p. 3 (finite truncations, substitution, and bivariate coefficients); Section 2, p. 4 (primitive directions and their bivariate order); Corollary 3.5 and its proof, pp. 11–12 (ordered factors and compatibility); proof of Corollary 3.7, p. 12 (diagonal coefficient and length).
