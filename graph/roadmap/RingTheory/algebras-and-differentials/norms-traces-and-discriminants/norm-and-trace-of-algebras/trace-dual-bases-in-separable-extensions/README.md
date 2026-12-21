# Trace-dual bases in separable extensions

Let $L/K$ be a finite separable field extension and $b=(b_i)_{i\in I}$ a $K$-basis of $L$, indexed by a finite set $I$. The trace-dual basis $b^\vee$ is the basis of $L$ dual to $b$ for the bilinear form $(x,y)\mapsto\operatorname{Tr}_{L/K}(xy)$: for each $i$, $b_i^\vee$ is the element of $L$ whose trace pairing with any $x\in L$ is the $i$-th coordinate of $x$ in $b$.

## Idea

Separability makes the trace form nondegenerate, so it identifies $L$ with its dual space over $K$, and the coordinate functionals of a basis become a second basis inside $L$ itself. Pairing against one basis reads coordinates in the other, the two bases pair by the Kronecker delta, and these pairings characterize the dual family. For a basis of powers $1,\alpha,\ldots,\alpha^{n-1}$, all the dual vectors come from one polynomial quotient $f(T)/(T-\alpha)$ and one derivative value $f'(\alpha)$, where $f$ is the minimal polynomial of $\alpha$. For example, for $\alpha^3=2$ over the rationals, the dual of $(1,\alpha,\alpha^2)$ is $(1/3,\alpha^2/6,\alpha/6)$.

## Statements

- [The trace-dual basis in the extension field](the-dual-basis.md)
- [Reading coordinates in the trace-dual basis](reading-coordinates.md)
- [Trace products of the dual and original basis vectors](pairing-the-two-bases.md)
- [Recognizing the trace-dual family by its pairings](recognizing-a-dual-family.md)
- [Taking the trace-dual basis twice recovers the original basis](dualizing-twice.md)
- [The trace-dual of a power basis from the minimal polynomial](dual-of-a-power-basis.md)

## Background

- [Dual basis of a perfect pairing](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/README.md)

## Related results

- [The trace pairing of a commutative algebra](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-trace-pairing.md)

## In Mathlib

- [The trace matrix of an indexed family](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L338 "Algebra.traceMatrix")

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (24.17), p. 150, for the trace-dual coordinates in the finite Galois closure used there.
- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of September 28, 2025, Theorem 3.7, pp. 6–7, for the explicit dual of a power basis over the rationals, not the arbitrary-base theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [trace-dual bases](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L537-L606), for the finite separable field-extension statements.
