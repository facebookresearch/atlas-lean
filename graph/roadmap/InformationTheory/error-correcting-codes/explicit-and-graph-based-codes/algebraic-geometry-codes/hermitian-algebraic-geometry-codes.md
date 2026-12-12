# Exact dimension and minimum distance of one-point Hermitian codes

For the Hermitian curve $y^q + y = x^{q+1}$ over $\mathbb{F}_{q^2}$ with $n = q^3$ finite rational points and $G = m P_\infty$, the one-point Hermitian code $C_m = C_{\mathcal{L}}(D, m P_\infty)$ has exact dual $C_m^\perp = C_{q^3 + q^2 - q - 2 - m}$ and explicitly known dimension and minimum distance for every $m$.

Let $q$ be a prime power, let $F = \mathbb{F}_{q^2}(x, y)$ be the Hermitian function field defined by $y^q + y = x^{q+1}$ of genus $g = q(q-1)/2$, let $P_\infty$ be the unique pole of $x$ and $y$, and let $D = \sum_{i=1}^{q^3} P_i$ be the sum of all $n = q^3$ affine $\mathbb{F}_{q^2}$-rational places. For any integer $m$, let $C_m = C_{\mathcal{L}}(D, m P_\infty)$ be the **one-point Hermitian code**.

1. **Basis and dimension:** The Weierstrass semigroup at $P_\infty$ is $H(P_\infty) = \langle q, q+1 \rangle$, and $\mathcal{L}(m P_\infty)$ has basis $\{x^i y^j : 0 \le i,\, 0 \le j \le q - 1,\, iq + j(q+1) \le m\}$. For $q^2 - q - 2 < m < q^3$, $\dim C_m = m + 1 - q(q-1)/2$.
2. **Self-duality family:** For every integer $m$,

$$
C_m^\perp = C_{q^3 + q^2 - q - 2 - m}.
$$

3. **Exact minimum distance (Stichtenoth; Yang–Kumar):** For $0 \le m < q^3$, writing $m = aq + b$ with $0 \le b \le a < q$ when $m < q^2 - q$, and in the middle range $q^2 - q \le m \le q^3 - q^2$, the exact minimum distance of $C_m$ equals the Goppa bound $d(C_m) = q^3 - m$ whenever $m$ lies in the semigroup $H(P_\infty)$ and $q^2 - q \le m \le q^3 - q^2$, while for all remaining $m \in [0, q^3 + q^2 - q - 2]$ the exact minimum distance is given by Yang–Kumar's closed-form piecewise formula.

## Depends on

- [Evaluation algebraic geometry code (Goppa code)](evaluation-algebraic-geometry-code.md)
- [Residue algebraic geometry code and dual code theorem](residue-algebraic-geometry-code-and-duality.md)

## Proof depends on

- [Residue algebraic geometry code and dual code theorem](residue-algebraic-geometry-code-and-duality.md)

## Expansion

Break down into: (1) pole orders $(x)_\infty = q P_\infty$, $(y)_\infty = (q+1) P_\infty$ and explicit basis of $\mathcal{L}(m P_\infty)$; (2) computation of $(dx) = (q^2 - q - 2) P_\infty$ and $(dx / \prod_{\alpha \in \mathbb{F}_{q^2}} (x - \alpha)) = (q^3 + q^2 - q - 2) P_\infty - D$ to prove duality; (3) exact minimum distance via Yang–Kumar's analysis of low-degree plane curves intersecting $\mathcal{H}_q$.

## Sources

- H. Stichtenoth, "A note on Hermitian codes over $\mathrm{GF}(q^2)$", *IEEE Transactions on Information Theory* **34** (1988), 1345–1348, [doi:10.1109/18.21267](https://doi.org/10.1109/18.21267).
- K. Yang and P. V. Kumar, "On the true minimum distance of Hermitian codes", in *Coding Theory and Algebraic Geometry*, Lecture Notes in Mathematics 1518, Springer, 1992, pp. 99–107, [doi:10.1007/BFb0087995](https://doi.org/10.1007/BFb0087995), Theorem 1.
