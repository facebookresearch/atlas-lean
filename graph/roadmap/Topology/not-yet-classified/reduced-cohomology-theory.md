# Reduced generalized cohomology theory

A reduced cohomology theory on based CW
complexes consists of contravariant functors $\tilde h^q$, one for each integer $q$, from the
based homotopy category of based CW complexes to abelian groups, together with isomorphisms
$\sigma_X:\tilde h^q(X)\cong\tilde h^{q+1}(S^1\wedge X)$ to the reduced suspension, natural in
based maps $f:X\to Y$, such that:
* for each subcomplex $A$ of $X$ containing the basepoint, the sequence
  $\tilde h^q(X/A)\to\tilde h^q(X)\to\tilde h^q(A)$ induced by the quotient map
  $X\to X/A$ and the inclusion $A\to X$ is exact at $\tilde h^q(X)$;
* for each family $(X_i)_{i\in I}$, indexed by a type in the universe of the spaces, the
  homomorphism $\tilde h^q(\bigvee_i X_i)\to\prod_i\tilde h^q(X_i)$ whose components are
  induced by the summand inclusions $X_i\to\bigvee_i X_i$ is bijective.

There is no dimension axiom. The vanishing of $\tilde h^q$ on the one-point space is not an
axiom: it follows from the wedge axiom (`ReducedCohomologyTheory.isZero_point`).

## Sources

- [A. Hatcher, *Algebraic Topology* (§4.E, p. 448)](<https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>): functors $h^n$, $n\in\mathbb Z$, on CW complexes with a basepoint $0$-cell and basepoint-preserving maps, with natural isomorphisms $h^n(X)\approx h^{n+1}(\Sigma X)$, satisfying the based homotopy axiom (i), here built into the based homotopy category, exactness (ii) and the wedge axiom (iii). Hatcher does not list the vanishing on a point as an axiom; [A. Hatcher, *Algebraic Topology* (§4.E, p. 449, comment (1))](<https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>) derives it from the wedge axiom.
