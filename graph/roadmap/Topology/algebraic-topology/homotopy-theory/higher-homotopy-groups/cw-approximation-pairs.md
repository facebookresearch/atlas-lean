# CW approximation of pairs: for every pair of spaces $(X, A)$ there are a CW pair $(Z, C)$ and a map of pairs $(Z, C) \to (X, A)$ restricting to weak homotopy equivalences $Z \to X$ and $C \to A$

Let $X$ be a topological space and $A \subseteq X$ a subspace. Then there exist a CW pair $(Z, C)$ and a map of pairs $f\colon (Z, C) \to (X, A)$ such that both $f\colon Z \to X$ and its restriction $f|_C\colon C \to A$ are weak homotopy equivalences.

## Proof sketch

By the CW approximation theorem for spaces, choose a CW complex $C$ and a weak homotopy equivalence $g\colon C \to A$. Apply relative CW approximation to the composite of $g$ with the inclusion $A \hookrightarrow X$. This gives a CW complex $Z$ containing $C$ as a subcomplex, built by attaching cells, and a weak homotopy equivalence $f\colon Z \to X$ extending that composite. Then $f(C) \subseteq A$, so $f$ is a map of pairs $(Z, C) \to (X, A)$, and its restriction to $C$ is $g$, which is a weak homotopy equivalence.

## Expansion

A good expansion of this node links each result it uses: Subcomplex of a CW complex: a closed subspace that is a union of cells, containing the closure of each of its cells, itself a CW complex; a CW pair $(X, A)$; Map of pairs of topological spaces $f\colon (X, A) \to (Y, B)$: a continuous map $f\colon X \to Y$ with $f(A) \subseteq B$; Weak homotopy equivalence: a map f: X → Y inducing isomorphisms π_n(X, x_0) → π_n(Y, f(x_0)) for all n ≥ 0 and all basepoints x_0; Relative CW approximation: for a continuous map $f\colon A \to X$ from a CW complex $A$ to a space $X$, there are a CW complex $Z$ obtained from $A$ by attaching cells, so containing $A$ as a subcomplex, and a weak homotopy equivalence $Z \to X$ restricting to $f$ on $A$.

## Depends on

- [Subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Proof depends on

- [CW approximation: for every space X there are a CW complex Z and a weak homotopy equivalence Z → X](cw-approximation-theorem.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
