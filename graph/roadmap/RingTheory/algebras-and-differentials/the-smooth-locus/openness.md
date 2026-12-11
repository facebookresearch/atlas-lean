# The smooth locus of a finitely presented algebra is open

For a finitely presented commutative algebra $A$ over a commutative ring $R$ with identity, the subset

$$\{\mathfrak p\in\operatorname{Spec}A\mid A_{\mathfrak p}\text{ is formally smooth over }R\}$$

is open in the Zariski topology on $\operatorname{Spec}A$. No Noetherian assumption on the base is required. Openness does not assert that this subset is nonempty or dense.

## Sources

- A. Gathmann, [*Algebraic Geometry*](https://agag-gathmann.math.rptu.de/class/alggeom-2002/alggeom-2002.pdf), Kaiserslautern course notes 2002/2003, Remark 4.4.9, pp. 66–67, for openness of the smooth points of a variety over an algebraically closed field, in the setting of the Jacobian criterion there. The relative statement over an arbitrary base ring is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.isOpen_smoothLocus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L123 "Algebra.isOpen_smoothLocus").
