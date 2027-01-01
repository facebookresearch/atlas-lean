# The Carlitz module identifies F_q(T) with the centralizer of τ in the twisted division ring

Let $q$ be a power of a prime $p$ and $K$ a field containing $\mathbb{F}_q$. The twisted polynomial ring $K\{\tau\}$ consists of the polynomials $\sum_i a_i \tau^i$ with $a_i \in K$, with the usual addition and the multiplication determined by $\tau a = a^q \tau$ for $a \in K$. It satisfies the left Ore condition, and $K(\tau)$ denotes its left division ring of fractions. Let $\phi : \mathbb{F}_q[T] \to K\{\tau\}$ be the $\mathbb{F}_q$-algebra map with $\phi(T) = \tau$ (the Carlitz module for the $\mathbb{F}_q[T]$-field structure on $K$ that sends $T$ to $0$).

Then $\phi$ extends to an injective ring homomorphism $\phi : \mathbb{F}_q(T) \to K(\tau)$, and its image is the centralizer of $\tau$ in $K(\tau)$:

$$
\phi(\mathbb{F}_q(T)) = \{u \in K(\tau) : u\tau = \tau u\}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The Carlitz module identifies F_q[T] with the centralizer of τ in a twisted polynomial ring](centralizer-of-tau-in-twisted-polynomials.md)

## Sources

- A. Eggink, "Hilbert's tenth problem for some noncommutative rings", *Annals of Pure and Applied Logic* 177(8), 2026, article 103745, doi:10.1016/j.apal.2026.103745; read as arXiv:2410.03485v1: Lemma 6.2.4, in the numbering of that version, here for the $\mathbb{F}_q[T]$-field structure with $T \mapsto 0$.
