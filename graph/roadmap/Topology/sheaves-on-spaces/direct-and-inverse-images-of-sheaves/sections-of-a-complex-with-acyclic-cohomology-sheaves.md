# Global sections of a complex with acyclic terms and cohomology sheaves

Let $C^\bullet$ be a cochain complex of sheaves of abelian groups on a topological space $X$, zero in negative degrees. Write $Z^q=\ker d^q$, $B^q=\operatorname{im} d^{q-1}$ with $B^0=0$, and $\mathcal H^q=Z^q/B^q$, taking images and quotients as sheaves. Suppose that for all $q\ge0$ and $p>0$,

$$
H^p(X,C^q)=H^p(X,\mathcal H^q)=0.
$$

Then for every $q\ge0$ the map

$$
H^q\bigl(\Gamma(X,C^\bullet)\bigr)\longrightarrow \Gamma(X,\mathcal H^q)
$$

sending the class of a global cocycle to its image in the cohomology sheaf is an isomorphism of abelian groups. Here $\Gamma(X,-)$ denotes global sections.

## Depends on

- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)
- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Kernel, domain and image form a short exact sequence](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/the-kernel-image-short-exact-sequence/kernel-image-ses-short-exact.md)
- [Connecting isomorphisms with acyclic middle term](../flasque-sheaves/delta-bijective-of-acyclic-middle.md)
- [First cohomology as a quotient of sections](../flasque-sheaves/sheaf-hone-add-equiv-quotient-sections.md)

## Expansion

Check the source for the lower bound on the degrees. Starting with the zero boundary sheaf, establish acyclicity of the cycles and boundaries before identifying the image of the differential on sections.

## Sources

- The Stacks Project, Tags 01F2 and 01F4. The argument for this formulation is in the contributing change.
