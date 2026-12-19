# Uniqueness with specified net inflows and a reference head for positive power losses

Let a finite pipe network be connected after ignoring arc directions. Prescribe all nodal net inflows and the head at one reference node. Fix every pump status and speed. Each running pump supplies the specified decreasing quadratic gain on its admissible flow interval. A stopped pump has an open lossy bypass represented by a short quadratic pipe. Passive pipes have drop

$$
D_e(q)=c_e\operatorname{sgn}(q)|q|^\alpha,\qquad c_e>0,\quad \alpha>0,
$$

where $q$ is signed flow, $\alpha$ is a fixed real exponent and $D_e(0)=0$.

If the steady water equations are feasible, exactly one pair of arc flows and nodal heads satisfies them with these data. The network may contain cycles, including cycles with running pumps.

## Depends on

- [Steady water flow with prescribed pump settings and reservoir data](supplied-head-equations.md)
- [Signed head drop for a pipe, running pump or lossy bypass](pipe-and-pump-head-drop.md)

## Proof depends on

- [Flow order agrees with head-drop order on an admissible arc](pipe-and-pump-drop-order.md)
- [Left kernel of the oriented incidence matrix](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/oriented-incidence-matrices/vec-mul-oriented-incidence-eq-zero-iff.md), for constancy of the head difference when the drops agree.
- The matrix transpose pairing (`Matrix.dotProduct_transpose_mulVec` in Mathlib).

## Sources

- M. K. Singh and V. Kekatos, [*On the Flow Problem in Water Distribution Networks: Uniqueness and Solvers*](https://doi.org/10.1109/TCNS.2020.3029150), *IEEE Transactions on Control of Network Systems* **8** (2021), no. 1, 462–474. Locations in [arXiv:1901.03676v2](https://arxiv.org/pdf/1901.03676v2): §III, Definition 1, Theorem 1, (6)–(8) and the extension to every positive exponent immediately after the proof, p. 3.
