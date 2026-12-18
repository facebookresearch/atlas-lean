# The Serre filtration and the associated graded cup product

Let $p\colon X\to B$ be a Serre fibration over a path-connected CW complex, with nonempty fibre $F$. Take coefficients in a commutative ring $R$ and suppose $\pi_1(B)$ acts trivially on $H^*(F;R)$. Let $X_i=p^{-1}(B^{(i)})$, with $X_{-1}=\varnothing$. Use the decreasing filtration

$$
F^sH^m=\ker\bigl(H^m(X;R)\longrightarrow H^m(X_{s-1};R)\bigr).
$$

For nonnegative $s,u,m,n$, cup product satisfies

$$
F^sH^m\smile F^uH^n\subseteq F^{s+u}H^{m+n}.
$$

The isomorphisms $E_\infty^{s,t}\cong F^sH^{s+t}/F^{s+1}H^{s+t}$ identify the limiting Serre product with the product induced on these quotients by cup product.

## Depends on

- [Products on the Serre pages and the sign on the second page](signed-product-on-the-serre-second-page.md)
- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)
- [Cup product](../homology-cohomology/cup-product.md)
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md)

## Proof depends on

- [The total-degree Leibniz rule for Serre differentials](serre-differentials-as-derivations.md)
- [Cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md)

## Informally uses

- [Pulling the Serre cross pairing back along a filtered diagonal](serre-pairing-along-a-filtered-diagonal.md)

## Sources

- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/9c132d351322990b96fa38d1e2701edf_MIT18_906S20_ch4.pdf), MIT 18.906, Spring 2020, §29, pp. 100–101, product structure and Theorem 29.2.
- John Rognes, [*Introduction to Spectral Sequences, II*](https://www.mn.uio.no/math/personer/vit/rognes/papers/AH+S.pdf), 6 February 2026, §§10–11, Theorems 10.1 and 11.1, pp. 11–12.
- John Rognes, [*Spectral Sequences*](https://www.mn.uio.no/math/personer/vit/rognes/kurs/mat9580v21/spseq.pdf), MAT9580, University of Oslo, Spring 2021, Proposition 6.2.7, pp. 120–121, and Theorem 6.4.9, p. 136, for convergence of pairings and the skeletal Hurewicz case.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.2, “Multiplicative Structure,” part (c), pp. 25–26.
