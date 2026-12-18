# Suspension homomorphism on homotopy groups

For a pointed compactly generated weak Hausdorff space $(X, x_0)$ and every integer $q \ge 1$, the reduced suspension functor $\Sigma X = S^1 \wedge X$ induces a canonical group homomorphism $E \colon \pi_q(X, x_0) \to \pi_{q+1}(\Sigma X, *)$ sending the based homotopy class of $f \colon S^q \to X$ to the class of $\mathrm{id}_{S^1} \wedge f \colon S^{q+1} \to \Sigma X$.

Let $S^q$ be the pointed $q$-sphere with basepoint $s_0$, identified with $S^1 \wedge S^{q-1}$ for $q \ge 1$. Under the based loop-suspension adjunction

$$
[\Sigma A, B]_* \cong [A, \Omega B]_*,
$$

the unit $\eta_X \colon X \to \Omega \Sigma X$ sends $x \in X$ to the loop $t \mapsto [t, x]$ in $\Sigma X$. For every $q \ge 1$, the **suspension homomorphism**

$$
E \colon \pi_q(X, x_0) \longrightarrow \pi_{q+1}(\Sigma X, *)
$$

is equivalently defined by $[f] \mapsto [\mathrm{id}_{S^1} \wedge f]$ or as the composite

$$
\pi_q(X, x_0) \xrightarrow{\;(\eta_X)_*\;} \pi_q(\Omega \Sigma X, c_*) \xrightarrow{\;\cong\;} \pi_{q+1}(\Sigma X, *),
$$

where the second isomorphism is the adjunction isomorphism $\pi_q(\Omega Y) \cong \pi_{q+1}(Y)$. For $q \ge 1$, $E$ is a group homomorphism, natural in based continuous maps $g \colon (X, x_0) \to (Y, y_0)$. Iterating $E$ on spheres produces the directed system

$$
\pi_{n+k}(S^n) \xrightarrow{\;E\;} \pi_{n+k+1}(S^{n+1}) \xrightarrow{\;E\;} \pi_{n+k+2}(S^{n+2}) \longrightarrow \cdots
$$

for every integer $k \ge 0$ and $n \ge 1$ (and for $k < 0$ once $n + k \ge 1$).

## Depends on

- [Smash product of based spaces](../smash-product-of-based-spaces.md)
- [Suspension of a topological space](../../homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)

## Proof depends on

- [Smash product of based spaces](../smash-product-of-based-spaces.md)
- [Suspension of a topological space](../../homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space.md)
- [Relative homotopy groups of a pair of spaces](../../homotopy-theory/higher-homotopy-groups/relative-homotopy-group.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.2, p. 360.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, Chapter 8, Section 6, and Chapter 11, Section 2.
