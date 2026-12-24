# Equivalences, local objects and localization at a module

Let $R$ be an algebra over the sphere spectrum and $E$ a cell right
$R$-module, used as the first input of the balanced smash.
Test maps $f:M\to N$ of left $R$-modules. An **$E$-equivalence**
is a map for which $1_E\wedge_R f:E\wedge_R M\to E\wedge_R N$ is a weak
equivalence. A module $W$ is **$E$-acyclic** if $E\wedge_R W\simeq 0$.

Write $\mathcal D_R$ for the derived category of left $R$-modules.
A module $L$ is **$E$-local** if every $E$-equivalence $f$ induces an
isomorphism of groups by precomposition:

$$
\mathcal D_R(N,L)\xrightarrow{f^*}\mathcal D_R(M,L).
$$

An **$E$-localization** of $M$ is an $E$-equivalence
$\lambda:M\to M_E$ with $M_E$ local for $E$.

## Depends on

- [Topological models for sphere algebras and their modules](module-models.md)
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md)
- [Derived mapping objects and stable invariants](../derived-mappings.md)

## Proof depends on

- [Stable exactness and long exact sequences](../stable-exactness.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=169),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, §1, pp. 155–156, definitions before Theorem 1.1.
