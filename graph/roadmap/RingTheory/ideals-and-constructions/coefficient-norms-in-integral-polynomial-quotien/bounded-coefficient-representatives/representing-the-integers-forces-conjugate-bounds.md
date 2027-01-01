# Representing the integers forces conjugate bounds

Let $\alpha\in\mathbb C$ and let $F\subseteq\mathbb Z$ be finite. Suppose that for every integer $N$ there are $n\ge 0$ and digits $a_0,\ldots,a_n\in F$ with

$$
N=\sum_{j=0}^n a_j\alpha^j.
$$

Then $\alpha$ is algebraic over $\mathbb Q$. The complex roots of its minimal polynomial over $\mathbb Q$ either all have modulus one or all have modulus strictly greater than one. Only representations of integers are assumed, not representations of every element of $\mathbb Z[\alpha]$.

## Depends on

- [Polynomial evaluation](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)
- [Algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md): algebraicity of $\alpha$ over $\mathbb Q$.
- [Minimal polynomial of an algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md): the conjugates of $\alpha$ over $\mathbb Q$ are the complex roots of its minimal polynomial (`isConjRoot_iff_aeval_eq_zero`).
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md) gives the absolute value used to compare each conjugate with the unit circle.

## Proof depends on

- [Sum of a geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Expansion

Compare the integer-only hypothesis with the full representation hypothesis in the cited introduction. Separate the unit-circle case from the exclusion of smaller moduli.

## Sources

Shigeki Akiyama, Jörg M. Thuswaldner and Toufik Zaïmi, *Characterisation of the numbers which satisfy the height reducing property*, Indagationes Mathematicae 26 (2015), 24–27, DOI 10.1016/j.indag.2014.03.003, arXiv:1402.1586v2, p. 1, for the height reducing property and the necessity question. The result is derived here.
