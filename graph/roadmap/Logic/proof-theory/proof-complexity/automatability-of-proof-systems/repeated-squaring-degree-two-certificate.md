# Degree-two certificate for the repeated-squaring example

For $n\ge1$, let (K) consist of the equations $x_i^2=x_i$ and $2x_iy_i=y_i$ for $1\le i\le n$, $y_i^2=y_{i+1}$ for $1\le i<n$, and $y_n^2=0$, in $2n$ real variables, with the box constraints $1-x_i^2\ge0$ and $1-y_i^2\ge0$ for every $i$, and let $p_n=\sum_{i=1}^n x_i-2y_1$ (the system of the [repeated-squaring example](sos-bit-complexity.md)).

**Lemma (O’Donnell).** Put $c_i=2^{2^{i-1}}$, so that $c_1=2$ and $c_{i+1}=c_i^2$. Then

$$
p_n=\sum_{i=1}^n\bigl(x_i-c_iy_i\bigr)^2-\sum_{i=1}^n\bigl(x_i^2-x_i\bigr)+\sum_{i=1}^n c_i\bigl(2x_iy_i-y_i\bigr)-\sum_{i=1}^{n-1}c_{i+1}\bigl(y_i^2-y_{i+1}\bigr)-c_n^2\,y_n^2
$$

is a polynomial identity, so $p_n\ge0$ has a [sum-of-squares certificate](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) of degree two from (K) in which every box multiplier is zero. Its coefficients are integers whose binary lengths add up to $O(2^n)$. Adding the square $(1/10)^2$ gives a degree-two certificate of $p_n\ge-1/100$ of the same order of length.

## Depends on

- [Sum-of-squares certificate of nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md)

## Sources

- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §2, system (K) and the explicit proof, pp. 59:3–4 (not read; unverified).
