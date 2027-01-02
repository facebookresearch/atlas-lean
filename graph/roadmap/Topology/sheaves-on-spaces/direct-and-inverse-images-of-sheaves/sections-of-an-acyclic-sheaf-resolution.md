# Global sections of an acyclic sheaf resolution

Let $X$ be a topological space and let

$$
0\longrightarrow A\longrightarrow C^0\xrightarrow{d^0}C^1\xrightarrow{d^1}C^2\longrightarrow\cdots
$$

be an exact sequence of sheaves of abelian groups on $X$. Suppose $H^p(X,C^j)=0$ for every $p>0$ and $j\ge0$. Write $\Gamma(X,-)$ for global sections. For every integer $q\ge0$ there is an isomorphism

$$
H^q\bigl(\Gamma(X,C^\bullet)\bigr)\cong H^q(X,A).
$$

On the left the complex starts with $\Gamma(X,C^0)$, omitting the augmentation. In degree zero the isomorphism identifies the kernel of $\Gamma(X,d^0)$ with $\Gamma(X,A)$.

## Depends on

- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)
- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Kernel, domain and image form a short exact sequence](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/the-kernel-image-short-exact-sequence/kernel-image-ses-short-exact.md)
- [First cohomology as a quotient of sections](../flasque-sheaves/sheaf-hone-add-equiv-quotient-sections.md)
- [Connecting isomorphisms with acyclic middle term](../flasque-sheaves/delta-bijective-of-acyclic-middle.md)

## Expansion

Check the source for the acyclicity hypotheses. Isolate the quotient of sections in degree one before shifting through the kernels in higher degrees.

## Sources

- The Stacks Project, Tags 01F2 and 01F4. The argument for this formulation is in the contributing change.
