# The fibre-to-base interchange sign on the Serre second page

Let $p\colon X\to B$ be a Serre fibration over a path-connected CW complex, with nonempty fibre $F$ over a chosen basepoint. Take coefficients in a commutative ring $R$ with identity. Suppose that $\pi_1(B)$ acts trivially on $H^*(F;R)$. Use the cohomological Serre sequence with the base degree first and the constant-coefficient identification

$$
E_2^{s,t}=H^s(B;H^t(F;R)).
$$

For $a\in E_2^{s,t}$ and $b\in E_2^{u,v}$ the product is

$$
ab=(-1)^{tu}\,\smile_{F*}(a\smile_B b)
\quad\text{in }H^{s+u}(B;H^{t+v}(F;R)).
$$

Here $\smile_B$ is the base cup product with values in the tensor product of the two coefficient modules. The map $\smile_{F*}$ is induced on base cohomology by the fibre cup pairing

$$
H^t(F;R)\otimes_R H^v(F;R)\longrightarrow H^{t+v}(F;R).
$$

On every page $r\ge 2$, multiplication is graded commutative in total degree: for $x\in E_r^{s,t}$ and $y\in E_r^{u,v}$,

$$
xy=(-1)^{(s+t)(u+v)}yx.
$$

The bidegrees have nonnegative integer entries. These formulas use no flatness assumption and do not identify base cohomology with a tensor product of cohomology groups.

## Depends on

- [Filtered cup products on the cohomological Serre pages](filtered-cup-products-on-the-cohomological-serre-pages.md)
- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md)
- [The cup product in singular cohomology](../homology-cohomology/cup-product.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Graded commutativity of the cup product](../homology-cohomology/cup-product-graded-commutativity.md)
- [Interchanging the two factors of a tensor product](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md)
- [The total-degree Leibniz rule for Serre differentials](serre-differentials-as-derivations.md): the next page multiplies classes of cycles by multiplying their representatives.

## Sources

The signed formula and total graded commutativity are derived here. The references below are inherited for conventions only.

- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/9c132d351322990b96fa38d1e2701edf_MIT18_906S20_ch4.pdf), MIT 18.906, Spring 2020, §29, product structure and Theorem 29.2, p. 101, for the bigraded coefficient algebra and total grading (not read; unverified).
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://web.archive.org/web/20241207185242id_/https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), copy archived 7 December 2024, §1.2, Theorem 1.14, p. 24, for trivial action, part (b) on p. 25 and the calculation on p. 27 for the coefficient pairing and sign (not read; unverified).
