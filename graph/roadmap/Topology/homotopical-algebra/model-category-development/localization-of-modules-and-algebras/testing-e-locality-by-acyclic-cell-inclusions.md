# Testing E-locality by acyclic cell inclusions

Let $R$ be an associative unital algebra over the sphere spectrum in
the EKMM model, $E$ a cell right $R$-module and $L$ a left $R$-module.
For a map $f:M\to N$ of left $R$-modules, call $f$ an $E$-equivalence
if the map of balanced smash products

$$
1_E\wedge_R f:E\wedge_R M\longrightarrow E\wedge_R N
$$

is a weak equivalence. Write $\mathcal D_R$ for the derived category
of left $R$-modules. Then the following conditions are equivalent:

1. $L$ is **$E$-local**. For every $E$-equivalence $f:M\to N$,
   precomposition induces an isomorphism of groups
   $f^*:\mathcal D_R(N,L)\to\mathcal D_R(M,L)$.
2. $L$ is **$E$-fibrant**. Whenever $i:U\hookrightarrow V$ is the
   inclusion of a subcomplex in a cell left $R$-module and $i$ is an
   $E$-equivalence, the map $L\to *$ to the terminal module has the
   right lifting property against $i$. In other words, each module
   map $u:U\to L$ extends to a module map $v:V\to L$ with $v\circ i=u$.

The second test restricts $i$ to subcomplex inclusions. It imposes no
separate $E$-acyclicity condition on $U$ or $V$. The first test allows
arbitrary left modules $M$ and $N$.

## Depends on

- [Topological models for sphere algebras and their modules](module-models.md)
- [Equivalences, local objects and localization at a module](module-locality.md)
- [A diagonal in every commutative square](../../../../CategoryTheory/morphism-and-object-properties/lifting-properties-and-factorization-systems/the-lifting-property-for-two-arrows/definition.md)

## Proof depends on

- [Strict extension into an E-local module](strict-extension-into-an-e-local-module.md)
- [Replacement preserving algebraic structure](../structured-replacements.md)
- [Derived mapping objects and stable invariants](../derived-mappings.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md)
- [Stable exactness and long exact sequences](../stable-exactness.md)

## Expansion

Test the lifting condition on inclusions into cones of $E$-acyclic cell
modules. Identify the two adjacent terms needed for bijectivity in the
exact sequence for an arbitrary $E$-equivalence.

## Sources

The criterion is derived here. The reference is for the terminology
of $E$-local and $E$-fibrant modules.

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=169),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Proposition 1.5 and Definition 1.2, p. 156 (not read; unverified).
