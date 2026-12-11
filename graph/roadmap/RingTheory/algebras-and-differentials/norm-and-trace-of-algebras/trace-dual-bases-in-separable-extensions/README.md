# Trace-dual bases in separable extensions

The field trace turns a basis of a finite separable extension into another basis of the same field. Pairing against one basis reads coordinates in the other. For a basis of powers, all the dual vectors can be read from one polynomial quotient and one derivative value.

## Constructing and reading the dual basis

- [The trace-dual basis in the extension field](the-dual-basis.md)
- [Reading coordinates in the trace-dual basis](reading-coordinates.md)
- [Trace products of the dual and original basis vectors](pairing-the-two-bases.md)

## Recognizing and recovering a basis

- [Recognizing the trace-dual family by its pairings](recognizing-a-dual-family.md)
- [Taking the trace-dual basis twice recovers the original basis](dualizing-twice.md)

## An explicit formula

- [The trace-dual of a power basis from the minimal polynomial](dual-of-a-power-basis.md)

## Related results

- [The trace pairing of a commutative algebra](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-trace-pairing.md)
- [The trace matrix of an indexed family](https://github.com/facebookresearch/atlas-lean/blob/49b7f1874ec7f41e67cf7b1af9ed734d99a0ec5a/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/discriminants-of-power-bases/trace-matrix.md)
- [The quotient by the chosen linear root factor](https://github.com/facebookresearch/atlas-lean/blob/0fa3fff82796283b1f5b6a18ada172673aa06723/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/dividing-a-minimal-polynomial-by-a-root-factor/quotient-by-the-root-factor.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (24.17), p. 150, for the trace-dual coordinates in the finite Galois closure used there.
- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of September 28, 2025, Theorem 3.7, pp. 6–7, for the explicit dual of a power basis over the rationals, not the arbitrary-base theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [trace-dual bases](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L537-L606), for the finite separable field-extension statements.
