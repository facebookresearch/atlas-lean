# Products on the Serre pages and the sign on the second page

Let $p\colon X\to B$ be a Serre fibration over a path-connected CW complex, with nonempty fibre $F$. Take coefficients in a commutative ring $R$ and suppose $\pi_1(B)$ acts trivially on $H^*(F;R)$. The cohomological Serre spectral sequence has natural $R$-bilinear products for $r\ge2$,

$$
E_r^{s,t}\times E_r^{u,v}\longrightarrow E_r^{s+u,t+v}.
$$

They are graded commutative for the total grading $|a|=s+t$ on $E_r^{s,t}$. In the identification $E_2^{s,t}=H^s(B;H^t(F;R))$ with constant coefficients, the product of $a\in E_2^{s,t}$ and $b\in E_2^{u,v}$ is

$$
ab=(-1)^{tu}\,\smile_{F*}(a\smile_B b).
$$

Here $\smile_B$ takes values in cohomology with coefficients in $H^t(F;R)\otimes_R H^v(F;R)$, and $\smile_{F*}$ applies the fibre cup pairing to these coefficients.

## Depends on

- [Cohomological Serre spectral sequence](cohomological-serre-spectral-sequence.md)
- [Cup product](../homology-cohomology/cup-product.md)
- [Fibre monodromy](local-coefficient-monodromy.md)

## Proof depends on

- [Graded commutativity of cup products](../homology-cohomology/cup-product-graded-commutativity.md)

## Informally uses

- [Pulling the Serre cross pairing back along a filtered diagonal](serre-pairing-along-a-filtered-diagonal.md)

## Expansion

Separate the filtered cochain multiplication from the identification on base cochains with graded coefficients. Use the two Alexander–Whitney maps of the bisimplicial construction in §29 for Serre fibrations. In the skeletal construction for Hurewicz fibrations, track the interchange of the first fibre degree and the second base degree.

## Sources

- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/9c132d351322990b96fa38d1e2701edf_MIT18_906S20_ch4.pdf), MIT 18.906, Spring 2020, §29, product structure and Theorem 29.2, p. 101, for the bigraded coefficient algebra and total grading.
- John Rognes, [*Introduction to Spectral Sequences, II*](https://www.mn.uio.no/math/personer/vit/rognes/papers/AH+S.pdf), 6 February 2026, §§10–11, Theorems 10.1 and 11.1, pp. 11–12.
- John Rognes, [*Spectral Sequences*](https://www.mn.uio.no/math/personer/vit/rognes/kurs/mat9580v21/spseq.pdf), MAT9580, University of Oslo, Spring 2021, Proposition 6.4.4, Lemma 6.4.5 and Theorem 6.4.9, pp. 134–136, for the sign convention in the Hurewicz construction.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.2, Theorem 1.14 and “Multiplicative Structure,” part (b), pp. 24–27, for the sign with trivial action.
