# Filtered Lee homology of a disjoint union

Let $D_1$ and $D_2$ be oriented link diagrams in two disjoint discs of the plane, and let $D_1\sqcup D_2$ be their union, a diagram of the split union of the two links. Then

$$
C_{\mathrm{Lee}}(D_1\sqcup D_2)\cong C_{\mathrm{Lee}}(D_1)\otimes_{\mathbb Q}C_{\mathrm{Lee}}(D_2)
$$

as cochain complexes, by an isomorphism that preserves the homological and the quantum gradings. It induces, for every $n$, an isomorphism

$$
\bigoplus_{i+j=n}H^i_{\mathrm{Lee}}(D_1)\otimes_{\mathbb Q}H^j_{\mathrm{Lee}}(D_2)\longrightarrow H^n_{\mathrm{Lee}}(D_1\sqcup D_2)
$$

that maps $\sum_{i+j=n}\sum_{a+b=p}F^aH^i_{\mathrm{Lee}}(D_1)\otimes F^bH^j_{\mathrm{Lee}}(D_2)$ onto $F^pH^n_{\mathrm{Lee}}(D_1\sqcup D_2)$ for every $p$, where $F$ is the descending quantum filtration.

## Depends on

- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)
- [Tensor product of homological complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)

## Proof depends on

- [Cube of resolutions and merge/split edge maps](../khovanov-homology/cube-of-resolutions-and-edge-maps.md)
- [Khovanov bigraded cochain complex and Khovanov homology](../khovanov-homology/khovanov-bigraded-chain-complex.md), for the two gradings
- [Filtered Künneth formula over a field](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/filtered-kunneth-formula-over-a-field.md)

## Expansion

The isomorphism of complexes is the one for the [Khovanov complex of a disjoint union](../khovanov-homology/khovanov-mirror-duality-and-disjoint-union.md), with the edge maps of Lee's algebra; an expansion checks the signs. The filtered statement on homology is the filtered Künneth formula.

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 7.4, Proposition 33, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7), for the disjoint union in Khovanov homology (not read; unverified).

The filtered statement for Lee homology and its proof are derived here.
