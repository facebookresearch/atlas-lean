# The associated graded algebra of the Weyl algebra is a polynomial algebra

Let $U$ be a finite-dimensional complex vector space with linear coordinates $x_1, \dots, x_d$, let
$\partial_1, \dots, \partial_d$ be the partial derivatives in these coordinates, and let $\mathcal{W}(U)$ be the Weyl algebra
of $U$. For an integer $n \ge 0$ let $\mathcal{W}_n$ be the span in $\mathcal{W}(U)$ of the monomials
$x^\alpha \partial^\beta$, for $\alpha, \beta \in \mathbb{N}^d$, of total degree
$\alpha_1 + \dots + \alpha_d + \beta_1 + \dots + \beta_d \le n$, and let $\mathcal{W}_{-1} = 0$. These subspaces filter
$\mathcal{W}(U)$: they increase with $n$, their union is $\mathcal{W}(U)$, and
$\mathcal{W}_m \mathcal{W}_n \subseteq \mathcal{W}_{m + n}$ for all $m, n \ge 0$. The associated graded algebra

$$
\mathrm{gr}\, \mathcal{W}(U) = \bigoplus_{n \ge 0} \mathcal{W}_n / \mathcal{W}_{n - 1}
$$

is isomorphic, as a graded algebra, to the algebra of polynomial functions on $U \oplus U^*$. Let $u_1, \dots, u_d$ be the
basis of $U$ dual to the coordinates. The isomorphism sends the classes of $x_i$ and $\partial_i$ in
$\mathcal{W}_1 / \mathcal{W}_0$ to the linear functions $(u, \xi) \mapsto x_i(u)$ and $(u, \xi) \mapsto \xi(u_i)$.

## Depends on

- [Weyl algebra of polynomial differential operators](../../../../Algebra/associative-algebras/weyl-algebra.md)
- [A semiring filtration compatible with the unit and multiplication](../../../../Algebra/graded-structures/filtered-rings-and-additive-groups/semiring-filtration.md), for the notion of a ring filtration
- [Associated Graded](../../../../Algebra/graded-structures/associated-graded/associated-graded.md), for the direct sum of the quotients of a filtration

## Proof depends on

- [Monomial basis of the Weyl algebra](monomial-basis.md)
- [Symbol mul](../../../../Algebra/graded-structures/associated-graded/symbol-mul.md), for the product of two classes
- [Mul comm of commutator mem](../../../../Algebra/graded-structures/associated-graded/mul-comm-of-commutator-mem.md), for the commutativity of an associated graded algebra

## Expansion

A good expansion links a page stating that $S T - T S \in \mathcal{W}_{m + n - 2}$ for all $S \in \mathcal{W}_m$ and
$T \in \mathcal{W}_n$, where $\mathcal{W}_k = 0$ for $k < 0$.

## Related topics

- [Sheaf of linear differential operators $\mathcal{D}_X$ and order filtration](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/d-modules-and-riemann-hilbert/sheaf-of-differential-operators-and-order-filtration.md): the filtration by order instead of total degree, on a smooth complex variety

## Sources

The main result is derived here. The definition of $\mathcal{W}(U)$ is credited on the page of the
[Weyl algebra](../../../../Algebra/associative-algebras/weyl-algebra.md), with the pages on which Howe treats its filtered and
graded forms.
