# The even Clifford subalgebra

For a quadratic form on a module over a commutative ring, the even Clifford subalgebra is the subalgebra spanned by products of an even number of generating vectors in the Clifford algebra. The empty product is its unit.

## Idea

Multiplying words of even length gives another even word. Replacing two equal vector factors by their quadratic value also preserves parity.

## Statements

- [Degree zero for the parity grading](degree-zero-for-the-parity-grading.md) (`CliffordAlgebra.even`)

## In Mathlib

- [Equivalence between the even subalgebras for a form and its negative (`CliffordAlgebra.evenEquivEvenNeg`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/EvenEquiv.lean#L246 "CliffordAlgebra.evenEquivEvenNeg").
- [The two parity components of the Clifford algebra (`CliffordAlgebra.evenOdd`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean#L35 "CliffordAlgebra.evenOdd").
