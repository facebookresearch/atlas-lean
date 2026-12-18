# Index sum of a vector field pointing outward on a compact convex set

Let $n \ge 1$, let $K \subseteq \mathbb{R}^n$ be a compact convex set with nonempty interior, let $c$ be an interior point of $K$, and let $f \colon K \to \mathbb{R}^n$ be continuous with

$$
\langle f(x), x - c \rangle > 0 \quad \text{for every } x \text{ in the boundary of } K .
$$

Suppose that every zero of $f$ has a neighbourhood in the interior of $K$ on which $f$ is continuously differentiable, and that the derivative $Df(x)$ is invertible at every zero $x$. Then $f$ has finitely many zeros, all in the interior of $K$, and

$$
\sum_{x \in K,\ f(x) = 0} \operatorname{sign} \det Df(x) = 1 .
$$

## Remarks

This is the Poincaré–Hopf index theorem for a compact convex set, whose Euler characteristic is $1$, written in the language of the Brouwer degree.

## Expansion

1. *Zeros.* The boundary condition rules out zeros on the boundary of $K$. By the inverse function theorem every zero is isolated, so the compact zero set is finite.
2. *Degree.* With $G$ the interior of $K$, the Brouwer degree $\deg(f, G, 0)$ is defined because $f$ has no zeros on the boundary of $G$, and by its regular-value formula it equals $\sum \operatorname{sign} \det Df(x)$ over the zeros of $f$. No page states the Brouwer degree yet; a good expansion adds it as a planned page (Deimling, *Nonlinear Functional Analysis*, Chapter 1, Theorem 1.1 and Section 2).
3. *Homotopy.* The maps $h_t(x) = (1 - t)(x - c) + t f(x)$ for $t \in [0, 1]$ satisfy $\langle h_t(x), x - c \rangle > 0$ on the boundary of $K$, so they have no zeros there. Homotopy invariance gives $\deg(f, G, 0) = \deg(x \mapsto x - c, G, 0) = 1$.

## Proof depends on

- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Klaus Deimling, *Nonlinear Functional Analysis*, Springer, 1985, Chapter 1, "Topological Degree in Finite Dimensions", Theorem 1.1 and §§2–3: existence, uniqueness, regular-value formula and homotopy invariance of the Brouwer degree.
