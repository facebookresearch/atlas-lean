# The quadratic elements of the Weyl algebra form a symplectic Lie algebra

Let $U$ be a finite-dimensional complex vector space with linear coordinates $x_1, \dots, x_d$, let
$\partial_1, \dots, \partial_d$ be the partial derivatives in these coordinates, and let $\mathcal{W}(U)$ be the Weyl algebra
of $U$, with the commutator $[S, T] = S T - T S$. The Weyl-ordered quadratic operators

$$
x_i x_j, \qquad \partial_i \partial_j, \qquad
\tfrac12 (x_i \partial_j + \partial_j x_i) = x_i \partial_j + \tfrac12 \delta_{ij} \qquad (1 \le i, j \le d)
$$

span a Lie algebra $\mathfrak{q}$ under the commutator. It is isomorphic to the symplectic Lie algebra
$\mathfrak{sp}(U \oplus U^*)$ of the complex-linear maps $X : U \oplus U^* \to U \oplus U^*$ with
$\omega(X a, b) + \omega(a, X b) = 0$ for all $a, b \in U \oplus U^*$, where
$\omega((u, \xi), (v, \eta)) = \eta(u) - \xi(v)$. One isomorphism sends $S \in \mathfrak{q}$ to the map $a \mapsto [S, a]$ on
the span of $\partial_1, \dots, \partial_d, x_1, \dots, x_d$, which is identified with $U \oplus U^*$ by sending $\partial_i$ to
the $i$-th vector of the basis of $U$ dual to the coordinates and $x_i$ to itself.

For $d \ge 1$ the span of the monomials $x_i x_j$, $x_i \partial_j$ and $\partial_i \partial_j$ is not closed under
commutators: it contains $\partial_1^2$ and $x_1^2$, but not $[\partial_1^2, x_1^2] = 4 x_1 \partial_1 + 2$.

## Depends on

- [Weyl algebra of polynomial differential operators](../../../../Algebra/associative-algebras/weyl-algebra.md)
- [Lie subalgebra](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-subalgebra.md)
- [The Lie bracket in a ring is the difference of two products](../../../../Algebra/nonassociative-algebras/nonunital-commutator-lie-algebras/the-lie-bracket-in-a-ring-is-the-difference-of-t/statement.md), for the commutator as a Lie bracket

## Proof depends on

- [Monomial basis of the Weyl algebra](monomial-basis.md), for the linear independence of $x_i$, $\partial_i$ and their quadratic monomials

## Expansion

A good expansion links:

- a page defining the symplectic Lie algebra $\mathfrak{sp}(V, \omega)$ of a finite-dimensional complex vector space $V$
  with a nondegenerate alternating bilinear form $\omega$;
- a page stating that the maps $c \mapsto \omega(b, c) \, a + \omega(a, c) \, b$, for $a, b \in V$, span
  $\mathfrak{sp}(V, \omega)$.

## Sources

The main result is derived here. The definition of $\mathcal{W}(U)$ and its credits are on the page of the
[Weyl algebra](../../../../Algebra/associative-algebras/weyl-algebra.md).
