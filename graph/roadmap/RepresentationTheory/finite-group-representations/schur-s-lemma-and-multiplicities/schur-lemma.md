# Schur's lemma

Let $F$ be a field, which need not be algebraically closed, and let $A$ be a nonzero associative
algebra over $F$ with a unit. Let $V_1$ and $V_2$ be representations of $A$, that is, $F$-vector
spaces with algebra homomorphisms $A \to \operatorname{End} V_1$ and $A \to \operatorname{End} V_2$
(left $A$-modules), and let $\varphi \colon V_1 \to V_2$ be a nonzero homomorphism of
representations: an $F$-linear map with $\varphi(a v) = a \varphi(v)$ for all $a \in A$ and
$v \in V_1$. Call a representation $V$ irreducible if $V \neq 0$ and its only subrepresentations
(subspaces invariant under the action of every $a \in A$) are $0$ and $V$. Then:

1. if $V_1$ is irreducible, $\varphi$ is injective;
2. if $V_2$ is irreducible, $\varphi$ is surjective;
3. if both $V_1$ and $V_2$ are irreducible, $\varphi$ is an isomorphism of representations.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md), for representations of $A$ as left $A$-modules
- [Linear map](../../../Algebra/modules/linear-map.md), for homomorphisms of representations, which are the $A$-linear maps
- [Simple module over a ring](../../../Algebra/modules/simple-module.md), for irreducible representations, which are the simple $A$-modules

## Proof depends on

- [Submodule](../../../Algebra/modules/submodule.md), for the kernel and the image of $\varphi$, which are subrepresentations

## Remarks

Mathlib proves the form for a module homomorphism out of or into a simple module over any ring:
[injective or zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L480 "LinearMap.injective_or_eq_zero"),
[surjective or zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L489 "LinearMap.surjective_or_eq_zero")
and
[bijective or zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L499 "LinearMap.bijective_or_eq_zero").
For representations of a monoid over a field it also proves
[the injective form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L56 "Representation.IsIrreducible.injective_or_eq_zero"),
[the surjective form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L60 "Representation.IsIrreducible.surjective_or_eq_zero")
and
[the bijective form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L64 "Representation.IsIrreducible.bijective_or_eq_zero").

## Sources

- A. Savage, [*(Topics in) Algebra I*](https://alistairsavage.ca/mat5141/notes/MAT5141-Algebra_I.pdf), Fall 2018, §1.1, pp. 5–7; Definition 4.1.1, p. 69; Lemma 4.2.1(a) and its proof, p. 74 (the kernel uses simplicity of the domain; the image uses simplicity of the codomain).
- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, §3.1, p. 98 (algebra representations as left modules).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Definitions 1.3–1.4 and convention after Proposition 1.5, p. 7; Definitions 1.9 and 1.11–1.13, pp. 7–8; Proposition 1.16, pp. 8–9. (not read; unverified)
