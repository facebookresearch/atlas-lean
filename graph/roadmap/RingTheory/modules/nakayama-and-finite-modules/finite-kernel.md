# Finite kernel of a surjection onto a finitely presented module

Let $R$ be a [ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md), not necessarily commutative, and let $M$ and $N$ be [modules](../../../Algebra/modules/module.md) over $R$. Assume $M$ is [finitely generated](../finitely-generated-module.md) and $N$ is [finitely presented](finite-presentation.md). Let $l: M\to N$ be a surjective [$R$-linear map](../../../Algebra/modules/linear-map.md). Then the kernel of $l$ is a [finitely generated](../finitely-generated-module.md) [submodule](../../../Algebra/modules/submodule.md) of $M$. This includes the cases where $M$ or $N$ is zero and where the kernel is zero.

## Remarks

[Module.FinitePresentation.fg_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L192 "Module.FinitePresentation.fg_ker") states this for a surjective linear map $l: M\to N$ with $M$ finitely generated and $N$ finitely presented: the kernel is finitely generated.

## Sources

- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.5.3 (5).
