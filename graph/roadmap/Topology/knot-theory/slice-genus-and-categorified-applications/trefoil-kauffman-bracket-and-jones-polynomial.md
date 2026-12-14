# Worked capstone: Kauffman bracket and Jones polynomial of the right-handed trefoil

Summing over all $2^3 = 8$ smoothing states of the standard $3$-crossing positive diagram of the right-handed trefoil $T_{2,3}$ yields unnormalized Jones polynomial $\widehat{J}_{T_{2,3}}(q) = q + q^3 + q^5 - q^9$ and normalized Jones polynomial $V_{T_{2,3}}(t) = t + t^3 - t^4$.

**Theorem.** Let $D$ be the standard $3$-crossing diagram of the right-handed trefoil $T_{2,3}$ (the closure of the $2$-strand positive braid $\sigma_1^3$, smoothly realized by the $xy$-plane mirror reflection $(x, y, -z)$ of the standard $(2, 3)$-torus curve), which has $c(D) = n_+(D) = 3$, $n_-(D) = 0$, and writhe $w(D) = +3$. Across its $2^3 = 8$ Kauffman states $\alpha \in \{0, 1\}^3$, the circle counts $k(\alpha)$ are:

- weight $|\alpha| = 0$: $k(000) = 2$ ($1$ state, the two nested Seifert circles);
- weight $|\alpha| = 1$: $k(100) = k(010) = k(001) = 1$ ($3$ states, each merging the two circles);
- weight $|\alpha| = 2$: $k(110) = k(101) = k(011) = 2$ ($3$ states, each splitting back into two circles);
- weight $|\alpha| = 3$: $k(111) = 3$ ($1$ state, splitting into three circles).

Consequently:

1. The unnormalized $q$-Kauffman bracket is

$$
\langle D \rangle_q = (q + q^{-1})^2 - 3q(q + q^{-1}) + 3q^2(q + q^{-1})^2 - q^3(q + q^{-1})^3 = q^{-2} + 1 + q^2 - q^6.
$$

2. Multiplying by the writhe normalization $(-1)^{n_-} q^{n_+ - 2n_-} = q^3$ gives the unnormalized Jones polynomial

$$
\widehat{J}_{T_{2,3}}(q) = q^3 \langle D \rangle_q = q + q^3 + q^5 - q^9.
$$

3. Dividing by $q + q^{-1}$ yields $V_{T_{2,3}}^{\mathrm{BN}}(q) = q^2 + q^6 - q^8$, i.e. $V_{T_{2,3}}(t) = t + t^3 - t^4$ under $t = q^2$ (matching $f_{T_{2,3}}(A) = (-A^3)^{-3} (-A^5 - A^{-3} + A^{-7}) = A^{-4} + A^{-12} - A^{-16}$ at $A = t^{-1/4}$). Since $\operatorname{span}_t V_{T_{2,3}}(t) = 4 - 1 = 3 = c(D)$ and $D$ is reduced alternating, $c(T_{2,3}) = 3$, and since $V_{T_{2,3}}(t) \ne V_{T_{2,3}}(t^{-1})$, $T_{2,3}$ is chiral.

## Depends on

- [Kauffman bracket state-sum polynomial](../combinatorial-link-polynomials/kauffman-bracket-polynomial.md)
- [Jones polynomial of an oriented link](../combinatorial-link-polynomials/jones-polynomial.md)
- [Standard torus curve](../distortion-of-knots/standard-torus-curve.md)
- [Reflection in the $xy$-plane](../knots-links-and-ambient-isotopy/reflect-z.md)

## Proof depends on

- [Kauffman bracket state-sum polynomial](../combinatorial-link-polynomials/kauffman-bracket-polynomial.md)
- [Ambient-isotopy invariance of the writhe-normalized Kauffman polynomial](../combinatorial-link-polynomials/writhe-normalized-kauffman-polynomial.md)
- [Jones polynomial of an oriented link](../combinatorial-link-polynomials/jones-polynomial.md)

## Sources

- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Sections 2-3, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Section 2, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
