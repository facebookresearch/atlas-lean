# Jones skein relation, uniqueness, and basic symmetries

The Jones polynomial $V_L(t)$ is uniquely characterized among oriented link invariants by $V_{\bigcirc}(t) = 1$ and its Conway-type skein relation, and satisfies mirror, disjoint-union, and connected-sum identities.

Let $(L_+, L_-, L_0)$ be a *skein triple* of nonempty oriented links that admit diagrams identical outside a small disk where $L_+$ has a single positive crossing, $L_-$ has a single negative crossing, and $L_0$ has the oriented smoothing of that crossing. Then:

1. **Skein relation:**

$$
t^{-1} V_{L_+}(t) - t V_{L_-}(t) = (t^{1/2} - t^{-1/2}) V_{L_0}(t),
$$

and equivalently, for the unnormalized $q$-variable polynomial $\widehat{J}_L(q)$ under $t^{1/2} = -q$,

$$
q^{-2} \widehat{J}_{L_+}(q) - q^2 \widehat{J}_{L_-}(q) = (q^{-1} - q) \widehat{J}_{L_0}(q).
$$

2. **Uniqueness:** Any oriented link invariant taking values in $\mathbb{Z}[t^{1/2}, t^{-1/2}]$ that satisfies the skein relation above and takes the value $1$ on the unknot equals $V_L(t)$ for every nonempty oriented link $L$.
3. **Mirror symmetry:** If $\overline{L}$ denotes the mirror image of $L$ under reflection in the $xy$-plane, then $V_{\overline{L}}(t) = V_L(t^{-1})$ and $\widehat{J}_{\overline{L}}(q) = \widehat{J}_L(q^{-1})$. Consequently, if $V_K(t) \ne V_K(t^{-1})$, then $K$ is chiral.
4. **Disjoint union and connected sum:** For nonempty oriented links $L_1, L_2$, $V_{L_1 \sqcup L_2}(t) = (-t^{1/2} - t^{-1/2}) V_{L_1}(t) V_{L_2}(t)$ (equivalently $\widehat{J}_{L_1 \sqcup L_2}(q) = \widehat{J}_{L_1}(q) \widehat{J}_{L_2}(q)$), and for any connected sum $L_1 \# L_2$, $V_{L_1 \# L_2}(t) = V_{L_1}(t) V_{L_2}(t)$.

## Depends on

- [Jones polynomial of an oriented link](jones-polynomial.md)
- [Reflection in the $xy$-plane](../knots-links-and-ambient-isotopy/reflect-z.md)
- [Chiral knot](../knots-links-and-ambient-isotopy/chiral.md)

## Proof depends on

- [Jones polynomial of an oriented link](jones-polynomial.md)
- [Kauffman bracket state-sum polynomial](kauffman-bracket-polynomial.md)
- [Ambient-isotopy invariance of the writhe-normalized Kauffman polynomial](writhe-normalized-kauffman-polynomial.md)

## Sources

- V. F. R. Jones, *Hecke algebra representations of braid groups and link polynomials*, Ann. of Math. (2) 126 (1987), no. 2, 335-388, Theorem 12.1 and Proposition 12.5, [doi:10.2307/1971403](https://doi.org/10.2307/1971403).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 3, Theorem 3.4 and Proposition 3.5, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
