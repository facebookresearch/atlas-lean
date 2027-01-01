# The quadratic reciprocity symbol for polynomials over a p-adic field

Let $p$ be a prime, let $K$ be a finite extension of $\mathbb Q_p$, and fix a uniformizer $\pi$ of $K$, meaning an element of value $1$ for its normalized discrete valuation. Let $t$ be an indeterminate. For a monic irreducible polynomial $q\in K[t]$ of positive degree and a polynomial $P\in K[t]$ not divisible by $q$, define the symbol $\left(\frac{P}{q}\right)_\pi$ to be $1$ if the second residue class at $q$ of the form

$$
\langle 1,\pi\rangle\otimes\langle 1,-P\rangle\otimes\langle 1,-q\rangle
$$

is zero, and $-1$ otherwise. Here $\langle a_1,\ldots,a_m\rangle$ is the diagonal form $\sum_{i=1}^m a_i x_i^2$, and the diagonal coefficients of a tensor product are all products of one coefficient from each factor.

## Depends on

- [The field of p-adic numbers](../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [The second residue class at an irreducible polynomial](second-residue-class-at-a-polynomial.md)

## Proof depends on

None.

## Sources

- Claudia Degroote and Jeroen Demeyer, "Hilbert's tenth problem for rational function fields over p-adic fields", J. Algebra 361 (2012), 172–187, doi:10.1016/j.jalgebra.2012.03.039, arXiv:1106.4912v1, Definition 3.1, p. 6.
