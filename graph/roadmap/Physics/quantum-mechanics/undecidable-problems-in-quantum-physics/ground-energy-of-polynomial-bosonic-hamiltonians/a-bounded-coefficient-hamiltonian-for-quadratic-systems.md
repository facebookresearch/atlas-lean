# A bounded-coefficient Hamiltonian for quadratic systems

Let $m\ge 1$, $r\ge 0$ and $k\ge 1$ be integers. Take $r$ polynomials
$q_1,\ldots,q_r\in\mathbb Z[y_1,\ldots,y_m]$ of total degree at most two, each with
at most $k$ nonzero terms and all coefficients of absolute value at most $k$.
The input gives $m,r,k$ and, for each polynomial, a list of the coefficients and exponent
tuples of its nonzero terms.

On $n=m+1$ modes let $X_j$ be position, $P_j$ momentum and
$N_j=(X_j^2+P_j^2-1)/2$ the number operator on the Schwartz space. Set

$$
H=\frac{N_n^4+\sum_{a=1}^r q_a(N_1,\ldots,N_m)^2}{r+1}.
$$

There is a computable construction of the normal form of $H$ with all positions before
all momenta and equal monomials collected. It is a symmetric, essentially self-adjoint
polynomial bosonic Hamiltonian of degree exactly eight. Each normal-form coefficient lies
in $\mathbb Q(i)$ and has modulus at most $2^{19}k^4$, independently of $m$ and $r$.

The infimum of the expectations of $H$ over unit Schwartz vectors is zero if the system
$q_1=\cdots=q_r=0$ has a solution in $\{0,1,2,\ldots\}^m$, and is at least $1/(r+1)$
otherwise. For $r=0$ the sum is empty and every tuple is a solution.

## Depends on

- [Polynomial bosonic Hamiltonians and their ground-energy problems](polynomial-bosonic-hamiltonians.md)
- [Computable maps between encoded types](../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)
- [Schwartz space](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Essentially self-adjoint operator and core](../../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md)

## Proof depends on

- [Polynomials in the number operators have the values of the polynomial as eigenvalues](polynomials-in-number-operators-have-their-values-as-eigenvalues.md)
- The canonical commutation relations on the Schwartz space and commutation of operators on different modes.

## Expansion

Check the coefficient estimate in the commit message, including collection of terms contributed by different equations, and the effect of the extra mode on the energy gap.

## Sources

The linked Hamiltonian and number-operator pages fix the conventions. The construction, coefficient bound and energy gap are derived here.
