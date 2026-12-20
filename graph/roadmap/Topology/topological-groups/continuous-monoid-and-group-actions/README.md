# Continuous monoid and group actions

Let $X$ be a topological space and let a set $M$ of scalars act on it by a map $M\times X\to X$. Continuity with the scalar fixed means that $x\mapsto m\cdot x$ is continuous for every $m\in M$; no topology on $M$ or continuity in $m$ is required.

## Idea

A rotation by a chosen angle is a continuous transformation of the circle. Asking how the rotation changes as the angle varies is a different question: it needs a topology on the parameter as well.

## Statements

- [Continuity with the acting element fixed (`ContinuousConstSMul`)](continuity-of-each-scalar-translation.md)
- [Action continuous for the discrete topology](continuous-smul-discrete.md) — Describes the complementary orbit-map condition when the space acted on is discrete.
- [Continuity for the discrete topology is joint continuity](continuous-smul-discrete-iff.md) — Shows how the orbit-map condition recovers joint continuity on a discrete target.
- [Continuity for the discrete topology via open stabilizers](continuous-smul-discrete-iff-is-open-sta.md) — Reduces continuity of orbit maps on a discrete group-set to openness of point stabilizers.
- [Stabilizers of an action continuous for the discrete topology are open](is-open-stabilizer.md) — Extracts the open-stabilizer consequence from the orbit-map condition.

## In Mathlib

- [The homeomorphism identifying the acting type with its domain-action copy](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Constructions/DomMulAct.lean#L48 "DomMulAct.mkHomeomorph")
- [Joint continuity in the acting element and the point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/MulAction.lean#L43 "ContinuousSMul")
