# For $n \ge 1$ and a pointed space $(X, x_0)$, the Hurewicz map $h\colon \pi_n(X, x_0) \to H_n(X)$ is a group homomorphism

Let $n \ge 1$, let $(X, x_0)$ be a pointed space, and fix a generator $\alpha$ of the infinite cyclic group $H_n(S^n)$. The Hurewicz map $h\colon \pi_n(X, x_0) \to H_n(X)$ sends the class of a based map $f\colon (S^n, s_0) \to (X, x_0)$ to $f_*(\alpha)$. It is a group homomorphism from the $n$-th homotopy group to the $n$-th singular homology group: $h([f] + [g]) = h([f]) + h([g])$ for all $[f], [g] \in \pi_n(X, x_0)$.

## Proof sketch

The sum $[f]+[g]$ is represented by $(f \vee g) \circ c$, where $c\colon S^n \to S^n \vee S^n$ collapses an equatorial $(n-1)$-sphere through $s_0$ to the wedge point. By the reduced homology of a wedge sum, the two inclusions induce an isomorphism $H_n(S^n) \oplus H_n(S^n) \to H_n(S^n \vee S^n)$, whose inverse is given by the two maps collapsing one summand. Each such collapse composed with $c$ is homotopic to the identity of $S^n$, so homotopy invariance gives $c_*(\alpha) = (\alpha, \alpha)$. Functoriality of singular homology then yields $h([f]+[g]) = (f \vee g)_*(\alpha, \alpha) = f_*(\alpha) + g_*(\alpha)$.

## Expansion

A good expansion of this node links each result it uses: Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate; For $n \ge 1$, $\pi_n(X, x_0)$ is in natural bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$; in particular $[f] = 0$ iff $f$ is homotopic through based maps to the constant map.

## Depends on

- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Homology groups of spheres](../singular-homology-theory/singular-homology/homology-of-spheres.md)
- [Hurewicz map h: π_n(X, x_0) → H_n(X), sending the class of f: S^n → X to f_*(α) for a fixed generator α of H_n(S^n)](hurewicz-map.md)
- [Integral singular homology](integral-homology.md)
- [Singular homology functor](../singular-homology-theory/singular-homology-functor.md)

## Proof depends on

- [Reduced homology of a wedge sum: for pointed spaces whose basepoints are closed and are deformation retracts of neighbourhoods, the inclusions induce an isomorphism $\bigoplus_\alpha \tilde H_n(X_\alpha) \cong \tilde H_n(\bigvee_\alpha X_\alpha)$](../singular-homology-theory/singular-homology/reduced-homology-wedge-sum.md)
- [Homotopic maps induce the same maps on singular homology](../singular-homology-theory/singular-homology/homology-homotopy-invariance.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
