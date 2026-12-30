# Homomorphisms of monoids with zero preserve nilpotence

Let $R$ and $S$ be monoids with zero, not necessarily commutative. Let $f:R\to S$ preserve multiplication, the identity and zero. An element $x$ is nilpotent if $x^n=0$ for some $n\in\mathbb N$, with $0\in\mathbb N$.

For every nilpotent element $x\in R$, its image $f(x)$ is nilpotent in $S$.

## Sources

Mathlib, [`IsNilpotent.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Defs.lean#L34-L38 "IsNilpotent.map"), with the definitions of [`IsNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L152-L153 "IsNilpotent") and [`MonoidWithZeroHomClass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Hom.lean#L60-L62 "MonoidWithZeroHomClass").
