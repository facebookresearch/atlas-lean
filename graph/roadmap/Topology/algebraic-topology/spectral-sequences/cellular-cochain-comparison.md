# Cellular cochains compute singular cohomology

Let $X$ be a finite CW complex and $G$ an abelian group. Write
$(C_*,d)$ for the integral cellular chain complex of $X$, with
$C_s=H_s(X^s,X^{s-1};\mathbb Z)$ for the skeleta starting at
$X^{-1}=\varnothing$. Put $C_s=0$ for $s<0$.

The cellular cochain complex with constant coefficients in $G$ is

$$
C^s_{\mathrm{cell}}(X;G)=\operatorname{Hom}_{\mathbb Z}(C_s,G),
\qquad \delta^s(\varphi)=\varphi\circ d_{s+1}.
$$

For each $s\geq 0$ there is an isomorphism with singular cohomology

$$
\ker\delta^s/\operatorname{im}\delta^{s-1}\cong H^s(X;G).
$$

In degree zero the incoming group is zero and the comparison is with
unreduced $H^0(X;G)$.

## Depends on

- [The cellular chain complex](../homology-cohomology/cellular-chain-complex.md)
- [Abelian group of homomorphisms](../../../GroupTheory/semigroups-and-monoids/hom-group-abelian.md)
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md)
- [The cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md): the connecting maps compare consecutive skeletal pairs.
- [Cellular chains compute singular homology](../homology-cohomology/cellular-homology.md): applied to the skeleta with integral coefficients.
- [The homology long exact sequence of a pair](../homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md): the relative groups of consecutive skeleta and their boundary homomorphisms.
- [The universal coefficient short exact sequence for Hom cochains](../../../CategoryTheory/homological-algebra/complexes-and-homology/hom-complexes-and-coefficients/universal-coefficient-sequences-for-full-hom-coc/hom-universal-coefficient-sequence-short.md): use relative singular chains and the coefficient group concentrated in degree zero.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology II*](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch2/), MIT 18.906, Spring 2020, §15, p. 47, the cellular cochain comparison with initial subcomplex $A=\varnothing$; p. 48, proof of Proposition 15.2, for the cocycle test by precomposition with the cellular boundary.
