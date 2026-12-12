# Cubic energy estimate for the Mourrat–Weber $\Phi^4_3$ split

Testing the smoother component of the Mourrat–Weber paracontrolled split against an odd power absorbs the mixed cubic and singular terms into the dissipative $L^{3p}$ energy, leaving only a higher-Besov norm to be controlled by parabolic regularity.

Let $(v,w)$ be the maximal local solution of the Mourrat–Weber split system for the renormalized dynamic $\Phi^4_3$ equation on $\mathbb{T}^3$, with initial data $(v_0,w_0)$ and enhanced-noise norm at most $K \ge 1$. Let $p>24$ be an even integer and let $\varepsilon>0$ be sufficiently small.

**Theorem (Mourrat–Weber cubic energy estimate).** There are constants $c_0,\kappa<\infty$, depending only on $p$, such that if the damping parameter satisfies $c\ge c_0K^{30p}$, then for every time $t$ before the maximal existence time,

$$
\|w(t)\|_{L^{3p-2}}^{3p-2}
+\int_0^t\|w(s)\|_{L^{3p}}^{3p}\,ds
\lesssim
\|w_0\|_{L^{3p-2}}^{3p-2}
+(cK)^\kappa\left(
1+\|v_0\|_{B^{-3\varepsilon}_{2p}}^{3p}
+\int_0^t\|w(s)\|_{B^{1+6\varepsilon}_p}^{p}\,ds
\right).
$$

The implicit constant depends only on $p$ and $\varepsilon$, not on $K$ or $c$.

## Depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Weakly singular convolution Gronwall lemma](weakly-singular-convolution-gronwall-lemma.md)

## Proof depends on

- [Paracontrolled local well-posedness of the 3D $\Phi^4_3$ equation](paracontrolled-local-well-posedness-of-3d-phi4.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p,q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Weakly singular convolution Gronwall lemma](weakly-singular-convolution-gronwall-lemma.md)

## Sources

- J.-C. Mourrat and H. Weber, *The dynamic $\Phi^4_3$ model comes down from infinity*, Comm. Math. Phys. 356 (2017), 673–753, Section 6, Theorem 6.1 and Proposition 6.2, [Springer](https://doi.org/10.1007/s00220-017-2997-4).
