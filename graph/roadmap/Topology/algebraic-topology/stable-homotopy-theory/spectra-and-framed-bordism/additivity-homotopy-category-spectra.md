# Additivity of the homotopy category of spectra

Let $h\mathrm{Sp}$ be the homotopy category of the stable infinity-category $\mathrm{Sp}$ of spectra. For spectra $A$ and $B$, write $[A,B]=\pi_0\operatorname{Map}_{\mathrm{Sp}}(A,B)$ and write $0$ for a zero object or the morphism that factors through it.

The category $h\mathrm{Sp}$ is additive. For all spectra $A,B$, the comparison $A\vee B\to A\times B$ from the coproduct to the product, with identity diagonal entries and zero off-diagonal entries, is an isomorphism. Together with the zero object, these binary biproducts give all finite biproducts, including the empty one. Write $\oplus$ for the biproduct. For every pair of morphisms $a,b\colon A\to B$, the composite

$$
A\xrightarrow{\Delta}A\oplus A\xrightarrow{a\oplus b}B\oplus B\xrightarrow{\nabla}B
$$

is their sum, where $\Delta$ is the diagonal and $\nabla$ the codiagonal. This law makes $[A,B]$ an abelian group, and composition is bilinear. Suspension $\Sigma$ induces an additive autoequivalence with inverse $\Omega$.

## Proof sketch

The finite products and coproducts of spectra pass to $h\mathrm{Sp}$, since the mapping-space universal properties pass to components. The canonical coproduct-to-product comparison is an equivalence in a stable infinity-category. The suspension pushout and the suspension equivalence identify $\operatorname{Map}_{\mathrm{Sp}}(A,B)$ with the double loop space of $\operatorname{Map}_{\mathrm{Sp}}(A,\Sigma^2 B)$, based at zero. This makes $[A,B]$ an abelian group naturally in both variables. Under the product identification $[A,B\oplus B]\cong[A,B]\times[A,B]$, the map induced by the codiagonal is a group homomorphism restricting to the identity on each summand. It therefore gives the same addition as the displayed composite. Naturality gives bilinearity, and suspension preserves the law because it is an equivalence and preserves biproducts.

## Depends on

- [The category of spectra](../spectra.md)
- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)

## Proof depends on

- [Stability of the infinity-category of spectra](stable-infinity-category-sp.md)

## Remarks

The cited version of *Higher Algebra* is an unpublished manuscript.

## Sources

- J. Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition 1.1.2.1 and Remarks 1.1.2.3–1.1.2.4 (pp. 21–22), Lemma 1.1.2.9 (proof on p. 25), and Remark 1.1.3.5 (p. 32).
