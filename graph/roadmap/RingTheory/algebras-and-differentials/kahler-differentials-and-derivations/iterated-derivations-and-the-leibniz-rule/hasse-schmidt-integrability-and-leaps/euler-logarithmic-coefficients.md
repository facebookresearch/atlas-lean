# Euler logarithmic coefficients of a Hasse–Schmidt sequence

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra and $E$ a Hasse–Schmidt sequence of finite length $m\geq 1$ on $A$ over $k$. Write $E^*$ for its inverse under composition. For $1\leq n\leq m$ define the $n$th **Euler logarithmic coefficient** by

$$
\varepsilon_n(E)=\sum_{j=1}^n j\, E^*_{n-j}\circ E_j.
$$

The integer $j$ acts through $k$. The inverse is on the left: in the product of operator series $E(t)^{-1}(t\,dE(t)/dt)$ the coefficients multiply by composition, with the rightmost map applied first. Here $E(t)=\sum_{i=0}^m E_i t^i$, and all degrees above $m$ are discarded.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Series maps and the group law for higher derivations](composition.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

None; this is a definition.

## Sources

- L. Narváez Macarro, [*Hasse–Schmidt derivations versus classical derivations*](https://arxiv.org/pdf/1810.08075v2), *A Panorama of Singularities*, Contemporary Mathematics **742** (2020), 157–179. Locations in arXiv:1810.08075v2 (7 January 2020): (1.5), p. 6, Definitions 1.2.8 and 1.2.11, pp. 7–8, and §1.2.14, first two displays, p. 9, in one variable through degree $m$.
