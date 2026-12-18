# Jones polynomial of an oriented link

The Jones polynomial $V_L(t)$ of a nonempty oriented link $L$ is obtained from the writhe-normalized Kauffman polynomial by substituting $A = t^{-1/4}$, and pairs with the unnormalized $q$-variable Jones polynomial $\widehat{J}_L(q)$.

Let $L$ be a nonempty oriented smooth link in $\mathbb{R}^3$ with $|L| \ge 1$ components and writhe-normalized Kauffman polynomial $f_L(A) \in \mathbb{Z}[A, A^{-1}]$. Every exponent of $A$ appearing with nonzero coefficient in $f_L(A)$ is congruent to $2(|L| - 1) \pmod 4$. The *normalized Jones polynomial* $V_L(t) \in \mathbb{Z}[t^{1/2}, t^{-1/2}]$ is defined by

$$
V_L(t) = f_L(t^{-1/4}).
$$

When $|L|$ is odd (in particular, for every knot), $V_L(t) \in \mathbb{Z}[t, t^{-1}]$; when $|L|$ is even, $V_L(t) \in t^{1/2} \mathbb{Z}[t, t^{-1}]$. For the unknot $U$, $V_U(t) = 1$, and for the $n$-component unlink $U_n$ ($n \ge 1$), $V_{U_n}(t) = (-t^{1/2} - t^{-1/2})^{n-1}$.

In the Khovanov variable $q$ with $t^{1/2} = -q$ (hence $t = q^2$), the *unnormalized Jones polynomial* $\widehat{J}_L(q) \in \mathbb{Z}[q, q^{-1}]$ and the *$q$-variable normalized Jones polynomial* $V_L^{\mathrm{BN}}(q) = \widehat{J}_L(q)/(q + q^{-1}) \in \mathbb{Z}[q, q^{-1}]$ satisfy

$$
\widehat{J}_L(q) = (q + q^{-1}) V_L^{\mathrm{BN}}(q), \qquad V_L^{\mathrm{BN}}(q) = V_L(t)\big|_{t^{1/2} = -q}.
$$

For any knot ($|L| = 1$), $V_K(t)$ involves only integer powers of $t = q^2$, so $V_K^{\mathrm{BN}}(q) = V_K(q^2)$.

## Depends on

- [Ambient-isotopy invariance of the writhe-normalized Kauffman polynomial](writhe-normalized-kauffman-polynomial.md)

## Proof depends on

- [Ambient-isotopy invariance of the writhe-normalized Kauffman polynomial](writhe-normalized-kauffman-polynomial.md)

## Sources

- V. F. R. Jones, *A polynomial invariant for knots via von Neumann algebras*, Bull. Amer. Math. Soc. (N.S.) 12 (1985), no. 1, 103-111, [doi:10.1090/S0273-0979-1985-15304-2](https://doi.org/10.1090/S0273-0979-1985-15304-2).
- V. F. R. Jones, *Hecke algebra representations of braid groups and link polynomials*, Ann. of Math. (2) 126 (1987), no. 2, 335-388, Section 12, [doi:10.2307/1971403](https://doi.org/10.2307/1971403).
- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Section 2, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
