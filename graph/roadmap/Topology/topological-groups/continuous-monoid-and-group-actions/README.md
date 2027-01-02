# Continuous monoid and group actions

Let $M$ and $X$ be topological spaces with a scalar action $M\times X\to X$, written $(m,x)\mapsto m\cdot x$. The action is continuous when this map is jointly continuous for the product topology. For a monoid or group action this is the continuity condition on the action itself; the definition needs no continuity assumption on multiplication in $M$.

## Idea

Rotating a point on a circle varies continuously when both the angle and the point vary. Checking continuity for each fixed angle would control only the second input. A discrete space makes the two-variable test particularly concrete: one can ask which acting elements send one point to another.

## Statements

- [Joint continuity of a scalar action (`ContinuousSMul`)](joint-continuity-of-a-scalar-action.md)
- [Action continuous for the discrete topology](continuous-smul-discrete.md) — Gives the orbit-map condition for joint continuity when the target carries the discrete topology.
- [Continuity for the discrete topology is joint continuity](continuous-smul-discrete-iff.md) — Shows how the orbit-map condition recovers joint continuity on a discrete target.
- [Continuity for the discrete topology via open stabilizers](continuous-smul-discrete-iff-is-open-sta.md) — Reduces continuity of orbit maps on a discrete group-set to openness of point stabilizers.
- [Stabilizers of an action continuous for the discrete topology are open](is-open-stabilizer.md) — Extracts the open-stabilizer consequence from the orbit-map condition.
- [Properly discontinuous actions have finite point stabilizers](finite-stabilizers-of-properly-discontinuous-actions.md)

## In Mathlib

- [Continuity in the point for each fixed scalar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ConstMulAction.lean#L60 "ContinuousConstSMul")
- [The homeomorphism identifying the acting type with its domain-action copy](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Constructions/DomMulAct.lean#L48 "DomMulAct.mkHomeomorph")
