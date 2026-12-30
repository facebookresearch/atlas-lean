# Semialgebraic subsets of the real line

Let $S \subseteq \mathbb R$ be a [semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md) in one real variable. Then there is a finite set $F \subset \mathbb R$ such that every connected component of $\mathbb R \setminus F$ is either contained in $S$ or disjoint from $S$. Consequently $S$ is a finite union of points and open intervals, bounded or not, and has finitely many connected components.

In particular, if $(s_k)$ and $(r_k)$ are sequences of real numbers with $s_1 > r_1 > s_2 > r_2 > \cdots$, then it is not possible that $s_k \in S$ and $r_k \notin S$ for all $k$.

## Depends on

- [Semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md)
- [Connected sets](../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md): components are maximal connected subsets.

## Proof depends on

- [Sign-condition normal form](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/exists-eq-set-of-sign-eval.md)
- [Root cuts for a polynomial sign test](root-cuts-for-a-polynomial-sign-test.md)
- [A degree bound on interlaced membership tests](a-degree-bound-on-interlaced-membership-tests.md)
- Intervals are preconnected and preconnected subsets of the real line are intervals (Mathlib, `isPreconnected_iff_ordConnected`).

## Expansion

Sort the distinct cuts and include a cut as a singleton exactly when it passes the sign test. Handle the empty list of cuts as one interval, the whole line. Check a published statement of the one-dimensional structure theorem and record its exact locator. The interlacing bound applies to the [stable planar matrix pairs](stable-planar-matrix-pairs-are-not-semialgebraic.md).

## Sources

The definition is that of [semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md). The main result is derived here.

For intervals see Mathlib, [preconnectedness and order connectedness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/IntermediateValue.lean#L473-L478).
