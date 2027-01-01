# The derived adjoint triple at an algebra unit

Let $R$ be a $q$-cofibrant commutative algebra over the sphere spectrum and $A$ an associative unital $R$-algebra with unit $\eta:R\to A$. Let $\mathcal D_A$ and $\mathcal D_R$ be the derived categories of left module spectra. Restriction of scalars $\eta^*:\mathcal D_A\to\mathcal D_R$ lies in the adjoint triple

$$
A\wedge_R^{\mathbf L}(-)\ \dashv\ \eta^*\ \dashv\ \mathbf R F_R(A,-).
$$

The right adjoint uses the left $A$-action by precomposition with right multiplication on $A$. For $L\in\mathcal D_A$ and $N\in\mathcal D_R$, evaluation at the unit after restriction gives a bijection

$$
\mathcal D_A(L,\mathbf R F_R(A,N))\cong\mathcal D_R(\eta^*L,N),
$$

natural contravariantly in $L$ and covariantly in $N$. Its inverse sends $f:\eta^*L\to N$ to the transpose of the action of $A$ on $L$ followed by $f$. No dualizability of $A$ over $R$ is required. The triple does not assert an identification of extension with coinduction.

## Depends on

- [Topological models for algebras over a commutative sphere algebra](algebra-models.md)
- [Relative tensor, Hom and change of scalars](../relative-modules-scalars.md): the extension and restriction functors and their derived adjunction.
- [Coinduction from the regular algebra bimodule](coinduction-from-the-regular-algebra-bimodule.md): the right adjoint and its unit evaluation map.
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

- [Replacement preserving algebraic structure](../structured-replacements.md): use the balanced tensor–Hom comparison with the module structures retained.
- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md): the derived smash of the regular $(R,A)$-bimodule with $L$ over $A$ identifies with $\eta^*L$.

## Sources

The explicit right adjunction and its naturality are derived here. For the existence of both adjoints and the conventions:

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=177),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VIII, Proposition 3.6, p. 164 (not read; unverified); §3 conventions, p. 163 (not read; unverified).
