# Testing finite presentation on a finite free cover

Let $A$ be a commutative ring with identity. Fix a surjective $A$-linear map $q:A^n\to M$
with $n$ finite. Then $M$ is finitely presented if and only if $\ker q$ is a finitely
generated $A$-module. The map $q$ may be any such surjection; it is not required to come
from a previously chosen finite presentation of $M$.

## Remarks

The equivalence [Module.FinitePresentation.fg_ker_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L215 "Module.FinitePresentation.fg_ker_iff") holds for a surjection from any finitely presented left
module over a ring with identity, not necessarily a commutative ring. It compares finite
generation of the kernel with finite presentation of the target. A finite free module is
a permissible source.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, the finite-free-cover kernel test is posed as Exercise 5.26, p. 29, and proved in its solution, p. 178; the source uses a finite free module over a commutative ring.
