# Ideal classes have representatives prime to a given ideal

Let $R$ be a Noetherian
integral domain of dimension at most one (every nonzero prime ideal is maximal) with fraction
field $K$, and let $\mathfrak{n}$ be a nonzero ideal of $R$. Then every class $x$ in the class
group $\mathrm{Cl}(R)$ (invertible fractional ideals modulo principal ones) is the class of an
ideal $\mathfrak{b}$ of $R$ that is invertible as a fractional ideal and satisfies
$\mathfrak{b} + \mathfrak{n} = R$.

This is K. Conrad, *The conductor ideal of an order*, Theorem 5.2(1) (p. 14), stated there for
orders in a number field, with its proof (pp. 14–15), which uses only that the ring is a
Noetherian domain of dimension at most one: write the class as $[\mathfrak{a}]^{-1}$; the primes
$\mathfrak{p}_1, \dots, \mathfrak{p}_r$ containing $\mathfrak{n}$ are finitely many (here:
they are minimal primes of $\mathfrak{n}$ in a Noetherian ring; Conrad's footnote 5, p. 14: "The
finiteness of the number of prime ideals containing n is true when O is an arbitrary
one-dimensional Noetherian domain"); a nonzero $x \in \mathfrak{a}$ with
$x \notin \mathfrak{p}_i\mathfrak{a}$ for all $i$ exists by the Chinese remainder theorem for
modules ((5.2), p. 15), and $\mathfrak{b} = x\mathfrak{a}^{-1}$ works.

For a Dedekind domain this is Mathlib's `ClassGroup.exists_mk0_eq_and_isCoprime`, which this
theorem generalizes.
