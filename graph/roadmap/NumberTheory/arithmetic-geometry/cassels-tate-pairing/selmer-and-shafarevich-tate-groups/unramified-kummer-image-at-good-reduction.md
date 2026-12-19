# The unramified Kummer image at good reduction

Let $R$ be a henselian discrete valuation ring with fraction field $k$ and finite residue field of characteristic $p$. Write $k^{\mathrm{nr}}$ for the fraction field of a strict henselization of $R$. Let $\phi:A\to B$ be an isogeny of abelian varieties over $k$ with good reduction, of degree prime to $p$. Let $A[\phi]$ be its kernel and $\kappa_\phi:B(k)\to H^1(k,A[\phi])$ its Kummer map. Then the image is precisely the unramified subgroup:

$$
\operatorname{im}(\kappa_\phi)=\ker\bigl(H^1(k,A[\phi])\longrightarrow H^1(k^{\mathrm{nr}},A[\phi])\bigr).
$$

Here $H^1$ denotes Galois cohomology.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties and their good reduction by extension to abelian schemes
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for $\phi$ and its kernel
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for the cohomology of the kernel and restriction

## Proof depends on

- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for the component groups of the special fibres
- Exactness of the integral Kummer sequence in flat cohomology for the extended isogeny and the identification of integral points with generic points by properness.
- Lang’s vanishing for the connected special fibre over the finite residue field and henselian lifting of a point on a smooth torsor.
- Comparison of flat and étale cohomology of the finite étale kernel and identification of the integral image with classes trivial over the strict henselization.

## Expansion

- Extend the isogeny to the models over $R$ and establish étaleness of its kernel using the degree condition. Check the component group hypotheses at good reduction.
- Identify the image of flat cohomology of the integral kernel in the generic fibre with the Kummer image and with the kernel of restriction to $k^{\mathrm{nr}}$.

## Sources

- K. Česnavičius, [*Selmer groups as flat cohomology groups*](https://webusers.imj-prg.fr/~kestutis.cesnavicius/selmer-flat.pdf#page=8), J. Ramanujan Math. Soc. 31 (2016), §2 and §2.1, p. 38, for the local field conventions and the two subgroups; Proposition 2.7(d), p. 42, and Remark 2.8, p. 43, for their equality in the good reduction case.
