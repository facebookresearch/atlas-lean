# Lifting criterion for covering maps

Let $p\colon E \to X$ be a [covering map](covering-map.md), let $A$ be a path-connected and locally path-connected space, let $f\colon A \to X$ be a continuous map, and let $a_0 \in A$ and $e_0 \in E$ be points with $p(e_0) = f(a_0)$. Write $f_*\colon \pi_1(A, a_0) \to \pi_1(X, f(a_0))$ and $p_*\colon \pi_1(E, e_0) \to \pi_1(X, f(a_0))$ for the homomorphisms induced on fundamental groups by $f$ and $p$. If the image of $f_*$ is contained in the image of $p_*$, then there is exactly one continuous map $F\colon A \to E$ with $F(a_0) = e_0$ and $p \circ F = f$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Lifting.lean#L511 "IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le"), in `Mathlib.Topology.Homotopy.Lifting`.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=70), Cambridge University Press, 2002, §1.3, Proposition 1.33, p. 61 (the lifting criterion; uniqueness of the lift is Proposition 1.34, p. 62).
