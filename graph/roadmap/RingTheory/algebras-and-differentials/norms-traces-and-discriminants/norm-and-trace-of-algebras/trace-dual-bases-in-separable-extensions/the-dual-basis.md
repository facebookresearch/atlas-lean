# The trace-dual basis in the extension field

Let $L/K$ be a finite separable field extension and $b=(b_i)_{i\in I}$ a $K$-basis of $L$, indexed by a finite set $I$. The **trace-dual basis** $b^\vee$ is the basis of $L$ dual to $b$ for the bilinear form

$$B(x,y)=\operatorname{Tr}_{L/K}(xy).$$

In other words, $b_i^\vee$ represents the functional taking an element of $L$ to its $i$-th coordinate in $b$: pairing $b_i^\vee$ with that element gives this coordinate. The vectors $b_i^\vee$ belong to $L$, not to the space of linear functionals.

## Related results

- [Separability, a nonzero trace and nondegeneracy of the trace pairing](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/separability-and-the-trace-pairing.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (24.17), p. 150, for the use of a dual basis under the trace pairing in the finite Galois closure. The pinned definition only requires a finite separable extension.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.traceDual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L547 "Module.Basis.traceDual").
