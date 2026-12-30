# Simple modules of an idempotent corner

Let $R$ be an associative ring with identity and $e\in R$ an idempotent, not necessarily central.
Write $B=eRe$ for the corner ring with identity $e$. All modules are unital left modules.

For a simple $R$-module $M$ with $eM\ne 0$, the additive subgroup $eM=\{em:m\in M\}$ with the action
$b\cdot x=bx$ of $B$ is simple. The assignment $M\mapsto eM$ induces a bijection from the
isomorphism classes of such $R$-modules to the isomorphism classes of simple $B$-modules.
For $e=0$ both collections are empty.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Idempotent element](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Membership in an idempotent corner](membership-in-an-idempotent-corner.md), for the description of $eRe$
- [Simple module over a ring](../../../Algebra/modules/simple-module.md)
- [Semilinear equivalences](../../../Algebra/modules/semilinear-equivalences/statement.md), for module isomorphisms over the identity ring map

## Proof depends on

- [The least nonzero submodule of a module coinduced from an idempotent corner](least-nonzero-submodule-of-corner-coinduction.md), for the $R$-module $\operatorname{Hom}_B(eR,S)$ when $S$ is a simple $B$-module
- [Linear map](../../../Algebra/modules/linear-map.md), for $B$-linear maps on $eR$
- [Submodule](../../../Algebra/modules/submodule.md), for submodules of $\operatorname{Hom}_B(eR,S)$

## Sources

- Mathlib, [`IsIdempotentElem.Corner`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L552-L583 "IsIdempotentElem.Corner") and [`IsSimpleModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L57-L61 "IsSimpleModule"), for the definitions of the corner ring and a simple module only.
- For the correspondence between simple modules: J. A. Green, *Polynomial Representations of $\mathrm{GL}_n$*, Lecture Notes in Mathematics 830, Springer, 1980, §6.2 (not read; unverified).
- Also for the correspondence between simple modules, and for the simplicity of $eM$: O. Ganyushkin, V. Mazorchuk and B. Steinberg, "On the irreducible representations of a finite semigroup", *Proceedings of the American Mathematical Society* 137 (2009), no. 11, doi:[10.1090/S0002-9939-09-09857-8](https://doi.org/10.1090/S0002-9939-09-09857-8); read as [arXiv:0712.2076v2](https://arxiv.org/abs/0712.2076v2), whose numbering is used: Lemma 6 and its proof, pp. 4–5, stated for right modules over an algebra over a commutative ring.
