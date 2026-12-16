# Cohomology operations

An unstable cohomology operation of type $(G, n; H, m)$ is a natural transformation $\theta \colon H^n(-; G) \Rightarrow H^m(-; H)$ of set-valued contravariant functors on CW complexes. A stable cohomology operation of degree $d \in \mathbb{Z}$ from $G$ to $H$ is a family $\theta_n \colon \widetilde{H}^n(-; G) \Rightarrow \widetilde{H}^{n+d}(-; H)$ commuting with reduced suspension isomorphisms.

Let $G$ and $H$ be abelian groups and let $n, m \ge 0$ be integers.

1. An **unstable cohomology operation** of type $(G, n; H, m)$ is a natural transformation of contravariant functors from the homotopy category of CW complexes to sets,

$$
\theta_X \colon H^n(X; G) \longrightarrow H^m(X; H),
$$

meaning that $f^*(\theta_Y(x)) = \theta_X(f^*(x))$ for every continuous map $f \colon X \to Y$ and every $x \in H^n(Y; G)$. No additivity is assumed in the definition of an unstable operation (for example, the cup square $x \mapsto x \smile x$ of type $(\mathbb{Z}, n; \mathbb{Z}, 2n)$ is not additive in general).
2. A **stable cohomology operation** of degree $d \in \mathbb{Z}$ with coefficients $(G, H)$ is a sequence of natural transformations $\theta_n \colon \widetilde{H}^n(X; G) \to \widetilde{H}^{n+d}(X; H)$ on pointed CW complexes (for all $n \in \mathbb{Z}$ with $n \ge 0$ and $n + d \ge 0$) such that $\sigma \circ \theta_n = \theta_{n+1} \circ \sigma$, where $\sigma \colon \widetilde{H}^q(X; -) \xrightarrow{\sim} \widetilde{H}^{q+1}(\Sigma X; -)$ is the suspension isomorphism. Every stable cohomology operation is automatically additive (a group homomorphism in every degree).

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Singular cohomology with coefficients in an abelian group](../../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)
- [Suspension of a topological space](../../homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space.md)

## Proof depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Singular cohomology with coefficients in an abelian group](../../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)

## Sources

- N. E. Steenrod and D. B. A. Epstein, [*Cohomology Operations*](https://doi.org/10.1515/9781400881734), Annals of Mathematics Studies **50**, Princeton University Press, 1962, Chapter I, Section 1.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.L, pp. 489–491.
