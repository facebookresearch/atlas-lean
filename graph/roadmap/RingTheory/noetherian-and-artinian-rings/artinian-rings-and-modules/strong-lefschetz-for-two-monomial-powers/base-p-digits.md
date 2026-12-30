# Strong Lefschetz in terms of the base-$p$ digits of two exponents

Let $K$ be any field of characteristic $p>2$ and let $a,b$ be integers at least two.
Write $A=K[x,y]/(x^a,y^b)$ and let $A_i$ be its component of total degree $i$, so that
$x$ and $y$ have degree one. The strong Lefschetz property requires a single $L\in A_1$
for which, for every pair of integers $i\ge 0$ and $m\ge 1$, the map

$$
A_i\longrightarrow A_{i+m},\qquad u\longmapsto L^m u
$$

is injective or surjective. Equivalently, its rank must be
$\min(\dim_K A_i,\dim_K A_{i+m})$, including rank zero when either space is zero.

Write the base-$p$ expansions

$$
a=\sum_{j=0}^k a_j p^j,\qquad b=\sum_{j=0}^{\ell} b_j p^j,
$$

with digits in $\{0,\ldots,p-1\}$ and $a_k,b_{\ell}\ne 0$. Interchange the two
variable–exponent pairs if necessary so that $k\le\ell$. Put $h=(p-1)/2$.

**Theorem.** The algebra $A$ has the strong Lefschetz property if and only if the
condition in the applicable case below holds.

1. If $k=\ell=0$ (both exponents are below $p$), then the condition is $a+b\le p+1$.
2. If $k=0<\ell$ (that is, $a<p\le b$), then the condition is $a\le 1+\min(b_0,p-b_0)$.
3. If $1\le k\le\ell$ (both exponents are at least $p$), then the following conditions
   must hold together:
    - $a_0$ and $b_0$ each lie in $\{h,h+1\}$, independently of one another.
    - $a_j=b_j=h$ for every $1\le j<k$; there are no such indices when $k=1$.
    - $a_k+b_k\le p-1$. If $k<\ell$, also $a_k\le b_k$; when $k=\ell$ there is no
      order requirement on the two leading digits.

In the last case the digits of $b$ above position $k$ are subject only to the
base-$p$ expansion conventions.

## Depends on

- The base is the [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) of the [field](../../../../Algebra/rings-and-fields/field.md), not its size.
- The [polynomial ring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), its [quotient](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) and the [quotient grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md) give $A$ and its pieces.
- Rank is the dimension of the [range](../../../../Algebra/modules/range-linear-map.md) of the multiplication [linear map](../../../../Algebra/modules/linear-map.md).
- [Digits from repeated division](../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/digits-from-repeated-division.md) number the digits starting at the units place.

## Proof depends on

- [Testing strong Lefschetz with the sum of the two variables](strong-lefschetz-iff-x-add-x.md) fixes the same test form in every degree.
- [The prime-power remainder test](prime-power-remainders.md) gives the inequalities to read from the units position up to the leading position of the shorter expansion.

## Sources

- Lisa Nicklasson, [*The strong Lefschetz property of monomial complete intersections in two variables*](https://doi.org/10.1007/s13348-017-0209-3), *Collectanea Mathematica* **69** (2018), no. 3, 359–375. Numbering in [arXiv:1703.07970v1](https://arxiv.org/abs/1703.07970v1): Definition 2.1, p. 2; Theorem 3.2, p. 5, and its proof, pp. 9–10 (not read; unverified).
