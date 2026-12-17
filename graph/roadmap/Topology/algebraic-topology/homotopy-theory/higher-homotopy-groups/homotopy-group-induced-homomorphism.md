# A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$

Let $n \ge 1$ and let $I = [0,1]$. Let $X, Y$ be topological spaces with points $x_0 \in X$, $y_0 \in Y$, and let $f\colon X \to Y$ be a continuous map with $f(x_0) = y_0$. For a map $\alpha\colon (I^n, \partial I^n) \to (X, x_0)$, the class $[f \circ \alpha] \in \pi_n(Y, y_0)$ depends only on the class $[\alpha] \in \pi_n(X, x_0)$. The resulting map

$$f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0), \qquad f_*[\alpha] = [f \circ \alpha],$$

is a group homomorphism.

These homomorphisms are functorial. If $g\colon Y \to Z$ is continuous with $g(y_0) = z_0$, then $(g \circ f)_* = g_* \circ f_*\colon \pi_n(X, x_0) \to \pi_n(Z, z_0)$. Moreover, $(\mathrm{id}_X)_*$ is the identity map of $\pi_n(X, x_0)$.

## Proof sketch

If $\alpha$ is a map $(I^n, \partial I^n) \to (X, x_0)$, then $f \circ \alpha$ is continuous and sends $\partial I^n$ to $y_0$. If $F$ is a homotopy rel $\partial I^n$ from $\alpha$ to $\alpha'$, then $f \circ F$ is a homotopy rel $\partial I^n$ from $f\alpha$ to $f\alpha'$, so $f_*$ is well defined. The sum in $\pi_n$ is defined by placing $\alpha$ on the half of the cube where $s_1 \le 1/2$ and $\beta$ on the other half. Hence $f \circ (\alpha + \beta) = (f \circ \alpha) + (f \circ \beta)$ holds as an equality of maps, so $f_*$ is a homomorphism. Functoriality follows from $(g \circ f) \circ \alpha = g \circ (f \circ \alpha)$ and $\mathrm{id}_X \circ \alpha = \alpha$.

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)
- [Group structure on higher homotopy groups](homotopy-group-foundations/homotopy-group-group-structure.md)

## Proof depends on

- [Homotopy relative to a subset](homotopy-group-foundations/homotopy-relative-subset.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
