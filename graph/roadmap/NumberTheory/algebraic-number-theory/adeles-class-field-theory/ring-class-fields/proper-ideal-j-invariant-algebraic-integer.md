# The j-invariant of a proper ideal is an algebraic integer

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $\mathcal{O}$ an order in $K$, and $\mathfrak{a}$ a proper fractional $\mathcal{O}$-ideal, that is, a lattice in $K$ that is a [proper ideal](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md) of $\mathcal{O}$. Then there is a prime $p$ such that its [$j$-invariant](../../../../Analysis/special-functions/elliptic-functions/j-invariant.md) $j(\mathfrak{a})$ is a root of the monic polynomial $-\Phi_p(X, X) \in \mathbb{Z}[X]$, where $\Phi_p$ is the [modular polynomial](../../../modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/the-modular-polynomial/modular-polynomial.md) of level $p$. In particular $j(\mathfrak{a})$ is an algebraic integer.

Following the first paragraph of Sutherland's proof of Theorem 20.12 (Lecture 20, p. 6): take a
principal ideal $\alpha\mathcal{O}$ of prime norm $p$. Then $\alpha\mathfrak{a} \subseteq \mathfrak{a}$ has index $p$ and is homothetic to $\mathfrak{a}$, so $\Phi_p(j(\mathfrak{a}), j(\mathfrak{a})) = 0$; and $-\Phi_p(X, X)$ is monic with integer coefficients.

## Depends on

- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)
- [JInvariant](../../../../Analysis/special-functions/elliptic-functions/j-invariant.md)
- [The modular polynomial](../../../modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/the-modular-polynomial/modular-polynomial.md)

## Proof depends on

- [Every proper ideal class contains ideals of prime norm](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/form-classes-and-proper-ideal-classes/prime-norm-ideals-in-every-class.md), applied to the principal class
- [The modular polynomial of prime level and cyclic sublattices](../../../modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/the-modular-polynomial/modular-polynomial-zero-iff-cyclic-sublattice.md), for $\Phi_p(j(\mathfrak{a}), j(\mathfrak{a})) = 0$
- [Exists modular Polynomial Data eval Symm](../../../modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/symmetry/exists-modular-polynomial-data-eval-symm.md) and [the modular polynomial of prime level as a product over cosets](../../../modular-forms-q-series/modular-forms/modular-functions/map-eval-j-function-eq-prod.md), for $\Phi_p \in \mathbb{Z}[X, Y]$
- [Leading term of the modular polynomial on the diagonal](../../../modular-forms-q-series/modular-forms/modular-functions/nat-degree-eval-x-and-leading-coeff.md), for $-\Phi_p(X, X)$ monic

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), the first paragraph of the proof of Theorem 20.12, and Corollary 20.13 (p. 6).
