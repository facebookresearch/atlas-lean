# The Carlitz module identifies F_q[T] with the centralizer of τ in a twisted polynomial ring

Let $q$ be a power of a prime $p$ and $K$ a field containing $\mathbb{F}_q$. In the twisted polynomial ring $K\{\tau\}$, whose elements are the polynomials $\sum_i a_i \tau^i$ with $a_i \in K$, with the usual addition and the multiplication determined by $\tau a = a^q \tau$ for $a \in K$, let $\phi : \mathbb{F}_q[T] \to K\{\tau\}$ be the $\mathbb{F}_q$-algebra map with $\phi(T) = \tau$ (the Carlitz module for the $\mathbb{F}_q[T]$-field structure on $K$ that sends $T$ to $0$).

Then $\phi$ is an injective ring homomorphism, and its image is the centralizer of $\tau$:

$$
\phi(\mathbb{F}_q[T]) = \{u \in K\{\tau\} : u\tau = \tau u\} = \Bigl\{\textstyle\sum_i c_i \tau^i : c_i \in \mathbb{F}_q\Bigr\}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- A. Eggink, "Hilbert's tenth problem for some noncommutative rings", *Annals of Pure and Applied Logic* 177(8), 2026, article 103745, doi:10.1016/j.apal.2026.103745; read as arXiv:2410.03485v1: Section 6.1, the description of the endomorphism ring of the Carlitz module used in the proof of Theorem 6.1.7, in the numbering of that version, here for the $\mathbb{F}_q[T]$-field structure with $T \mapsto 0$.
