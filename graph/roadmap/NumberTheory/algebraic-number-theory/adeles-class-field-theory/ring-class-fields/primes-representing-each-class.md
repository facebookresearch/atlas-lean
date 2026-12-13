# Primes of the ring class field representing each class

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $\mathcal{O}$ an order in $K$ with class group $C(\mathcal{O})$, and $L$ the [ring class field](ring-class-field.md) of $\mathcal{O}$. For every class $\alpha \in C(\mathcal{O})$ there is a prime $\mathfrak{p}$ of $K$ such that:

1. $\mathfrak{p} \cap \mathcal{O}$ is a proper $\mathcal{O}$-ideal of prime norm $p$ in the class $\alpha$;
2. $p$ is unramified in $K$ and $\mathfrak{p}$ is unramified in $L$;
3. each value $j(\mathfrak{b})$, for $\mathfrak{b}$ a proper fractional $\mathcal{O}$-ideal, is the $j$-invariant of an elliptic curve over $L$ with good reduction at every prime $\mathfrak{q}$ of $L$ above $\mathfrak{p}$;
4. the values $j(\mathfrak{b})$ are distinct modulo every such $\mathfrak{q}$.

## Depends on

- [Ring class field of an imaginary quadratic order](ring-class-field.md)
- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)

## Proof depends on

- [Every proper ideal class contains ideals of prime norm](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/form-classes-and-proper-ideal-classes/prime-norm-ideals-in-every-class.md), for infinitely many candidates in condition 1
- [Only finitely many primes ramify in a number field extension](../../discriminants-ramification/ramification-in-extensions-of-number-fields/finite-ramified-primes.md), for condition 2
- [Integer coefficients of the class equation of an imaginary quadratic order](class-equation-integer-coefficients.md), for the values $j(\mathfrak{b})$ lying in $L$ as roots of the class equation

## Proof sketch

The class $\alpha$ contains infinitely many proper $\mathcal{O}$-ideals of prime norm. Conditions 2–4 each exclude only finitely many primes: ramification in $K/\mathbb{Q}$ and $L/K$ occurs at finitely many primes; for 3, choose curves over $L$ with the given $j$-invariants, and their discriminants generate principal ideals divisible by finitely many primes of $L$ (Lecture 21, §21.1, p. 2); for 4, see the Expansion. So some ideal of prime norm in $\alpha$ comes from a prime $\mathfrak{p}$ of $K$ satisfying all four conditions.

## Expansion

The notes assert, without argument, that conditions 2–4 together exclude only finitely many primes. Two steps are left implicit, and a good expansion states and links each:

- **Condition 4.** The product of the differences of the distinct values $j(\mathfrak{b})$ is a nonzero algebraic integer of $L$, since the values are algebraic integers, so it lies in only finitely many primes of $L$; away from those primes the values stay distinct.
- **Ideals and primes.** For $p$ not dividing the conductor of $\mathcal{O}$, a proper $\mathcal{O}$-ideal of prime norm $p$ is $\mathfrak{p} \cap \mathcal{O}$ for a unique prime $\mathfrak{p}$ of $K$ above $p$; this correspondence turns the ideals of prime norm in the class $\alpha$ into primes of $K$.

## Remarks

Every class contains infinitely many ideals of prime norm (Lecture 20, Theorem 20.11), and (ii)–(iv) exclude only finitely many primes (Lecture 21, proof of Theorem 21.1).

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 21](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec21.pdf), proof of Theorem 21.1, conditions (i)–(iv) and the sentence after them (p. 3), and §21.1 (p. 2, good reduction away from finitely many primes); [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), Theorem 20.11 (p. 6).
