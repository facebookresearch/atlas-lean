# The modular polynomial of prime level and cyclic sublattices

Let $p$ be a prime and $\Phi_p$ the [modular polynomial](modular-polynomial.md) of level $p$. For lattices $L_1, L_2 \subset \mathbb{C}$ with [$j$-invariants](../../../../../Analysis/special-functions/elliptic-functions/j-invariant.md) $j(L_1)$ and $j(L_2)$,

$$\Phi_p\bigl(j(L_1), j(L_2)\bigr) = 0$$

if and only if $L_1$ is [homothetic](../../../../../Analysis/special-functions/elliptic-functions/homothetic-complex-period-lattices/is-homothetic.md) to a sublattice of $L_2$ of index $p$; equivalently, $L_2$ is homothetic to a sublattice of $L_1$ of index $p$. Such sublattices are cyclic, since their index is prime. For $L = \mathbb{Z} + \mathbb{Z}\tau$ with $\tau \in \mathcal{H}$, the sublattices of index $p$ are $\mathbb{Z} + \mathbb{Z}p\tau$ and $\mathbb{Z}p + \mathbb{Z}(\tau + k)$ for $0 \le k < p$.

## Remarks

Over $\mathbb{C}$, with an elliptic curve identified with a torus $\mathbb{C}/L$ and a cyclic isogeny of degree $p$ with an inclusion of a cyclic sublattice of index $p$, this is Sutherland's Theorem 20.3 for prime level: $\Phi_p(j_1, j_2) = 0$ exactly when $j_1$ and $j_2$ are the $j$-invariants of curves related by a cyclic isogeny of degree $p$. The general statement over algebraically closed fields of characteristic prime to the level is [the modular polynomial detects cyclic isogenies](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/modular-polynomial-and-cyclic-isogenies.md), whose expansion asks for this lattice description.

## Depends on

- [The modular polynomial](modular-polynomial.md)
- [JInvariant](../../../../../Analysis/special-functions/elliptic-functions/j-invariant.md)
- [Homothetic period pairs](../../../../../Analysis/special-functions/elliptic-functions/homothetic-complex-period-lattices/is-homothetic.md)

## Proof depends on

- [Every lattice is homothetic to the lattice of a point of the upper half-plane](../../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/form-classes-and-proper-ideal-classes/exists-is-homothetic-of-tau.md), to write $L_1 = \mathbb{Z} + \mathbb{Z}\tau$ up to homothety
- [The modular polynomial of prime level as a product over cosets](../../modular-functions/map-eval-j-function-eq-prod.md), for the roots of $\Phi_p(j(\tau), Y)$
- [`C_p` for a prime `p`](../../../../algebraic-number-theory/quadratic-fields/coset-representatives-for-the-modular-polynomial/modular-polynomial-reps-prime.md), for the sublattices of index $p$
- [Sutherland's Theorem 15.5](../../../../../Analysis/special-functions/elliptic-functions/jinvariant-determines-homothety/j-invariant-eq-iff-is-homothetic.md), for equal $j$-invariants exactly when the lattices are homothetic

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), Definition 20.1, Lemma 20.2, and Theorem 20.3 with its proof for prime level, which proves this lattice form (p. 2).
