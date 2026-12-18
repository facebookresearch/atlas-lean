# Products on the Serre pages and the sign on the second page

Let $p\colon X\to B$ be a Serre fibration over a path-connected CW complex, with nonempty fibre $F$. Take coefficients in a commutative ring $R$ and suppose $\pi_1(B)$ acts trivially on $H^*(F;R)$. The cohomological Serre spectral sequence has natural $R$-bilinear products for $r\ge2$,

$$
E_r^{s,t}\times E_r^{u,v}\longrightarrow E_r^{s+u,t+v}.
$$

They are graded commutative for the total grading $|a|=s+t$ on $E_r^{s,t}$. Identify $E_2^{s,t}$ with $H^s(B;H^t(F;R))$ using constant coefficients. In the convention of Hatcher, §1.2, part (b), the product of $a\in E_2^{s,t}$ and $b\in E_2^{u,v}$ is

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

## Expansion

Separate the filtered cochain multiplication from the identification on base cochains with graded coefficients. Use the two Alexander–Whitney maps of the bisimplicial construction in §29 for Serre fibrations. For the sign, compare the order of the base and fibre factors in the two cellular cross products of Hatcher, §1.2, p. 27.

## Sources

- Haynes Miller, [*Algebraic Topology II*, Chapter 4](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/9c132d351322990b96fa38d1e2701edf_MIT18_906S20_ch4.pdf), MIT 18.906, Spring 2020, §29, product structure and Theorem 29.2, p. 101, for Serre fibrations, the bigraded coefficient algebra, total grading and bisimplicial construction.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://web.archive.org/web/20241207185242id_/https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), copy archived 7 December 2024, §1.2, Theorem 1.14, p. 24 (trivial action), and part (b) on p. 25 with the calculation on p. 27 (coefficient pairing and sign).
