# Möbius function of the subspace lattice

Let $V$ be a finite-dimensional vector space over a finite field $F$ with $q$ elements.
Write $\mu$ for the integer-valued Möbius function of the [subspace lattice](../../../Algebra/modules/submodule.md)
of $V$, ordered by inclusion. One may use any equality test on subspaces and any enumeration
of each finite interval without repetition.

For subspaces $U \subseteq W$ of $V$, set $k = \dim_F W - \dim_F U$. Then

$$
\mu(U,W) = (-1)^k q^{k(k-1)/2}.
$$

When $U=W$, the exponent of $q$ is zero and the value is $1$.

## Sources

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, Chapter 3.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368.
