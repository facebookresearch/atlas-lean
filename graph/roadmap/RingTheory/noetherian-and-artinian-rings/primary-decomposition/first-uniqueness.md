# First uniqueness theorem for primary decomposition

Suppose that $I=\bigcap_{i=1}^r Q_i$ is a minimal primary decomposition in a commutative
ring $A$ with identity. Its component radicals can be recovered from $I$ without specifying
the decomposition:

$$
\{\sqrt{Q_i}:1\leq i\leq r\}
=\{P\mid P\text{ is a prime ideal of }A,\ P=\sqrt{(I:x)}\text{ for some }x\in A\}.
$$

These are the associated primes of the ideal in the radical-of-colon convention. In particular,
the number of components and the set of their radicals are the same for all minimal primary
decompositions of $I$.

## Remarks

The submodule version [Submodule.IsMinimalPrimaryDecomposition.image_radical_eq_associated_primes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L127 "Submodule.IsMinimalPrimaryDecomposition.image_radical_eq_associated_primes") works over a commutative semiring with identity,
for a module $M$ whose additive structure is a commutative monoid. Given a minimal primary
decomposition of $N\subseteq M$, it identifies the set of radicals of $(Q:M)$ for the
components $Q$ with the associated primes of $N$ in $M$: the prime ideals of the form
$\sqrt{(N:x)}$ for $x\in M$ ([Submodule.IsAssociatedPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean#L61 "Submodule.IsAssociatedPrime")).
Here $(Q:M)$ consists of the scalars carrying $M$ into $Q$ and $(N:x)$ of those carrying
$x$ into $N$. For $M=A$ and $N=I$, the former colon is $Q$ itself. In a minimal decomposition
distinct components have distinct radicals, so their number is the cardinality of this set.

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern 2013/14 notes (PDF of April 2, 2026), Definition 8.25(a) and Proposition 8.27, pp. 76–77.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (March 23, 2020), Theorem 19.10, p. 91.
