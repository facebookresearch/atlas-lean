# Multiplicative Serre spectral sequence

For the cohomological Serre spectral sequence of a Serre fibration over a path connected CW base, take coefficients in a commutative ring $R$ and assume the action of $\pi_1(B)$ on fibre cohomology is trivial. The pages from $E_2$ onward have products that add bidegrees. For terms of bidegrees $(s,t)$ and $(s',t')$ on $E_2$, use the cup product on the base with constant coefficients paired by the fibre cup product, with sign $(-1)^{ts'}$. The limiting product is the associated graded product of the cup product on $H^*(E;R)$.

For a homogeneous element $a\in E_r^{s,t}$ and an element $b$ on the same page, the differential obeys the Leibniz rule

$$
d_r(ab)=d_r(a)b+(-1)^{s+t}a\,d_r(b).
$$

Knowing a differential on generators can therefore determine it on an entire ring. A central example is the transgression: a class surviving on the fibre edge at $(0,r-1)$ can have a differential at $(r,0)$ on the base edge. Identifying such differentials can encode a characteristic class of the fibration.

The limiting ring has an associated graded multiplication. Even after recovering the underlying groups, products between lifts of graded classes can acquire terms in higher filtration. Those terms are a separate multiplicative extension problem.

## Depends on

- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md): its bidegrees locate products and transgressions.
- [The cup product](../homology-cohomology/singular-cohomology-and-cup-products/cup-product.md): it supplies both the fibre pairing and the multiplication on the abutment.
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md): passing from the associated graded ring to the cohomology ring can require further calculations.

## Expansion

Construct filtered cross products for a product of two fibrations and
pull them back along a cellular approximation of the diagonal of the
base. Derive the Leibniz rule from the relative cochain product and
the sign on the second page by interchanging the fibre and base
degrees. Show that the products respect the abutment filtration and
induce its associated graded product.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology II*](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch4/), Chapter 4, Theorem 29.2 for the multiplicative cohomology sequence of a Serre fibration.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.2, “Multiplicative Structure,” on the product and the differential.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.008), second edition, “The Leray–Serre spectral sequence II.”
