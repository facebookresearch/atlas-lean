# The prime-power remainder test

Let $K$ be a field of characteristic $p>2$ and $a,b\ge 2$ integers. Give
$A=K[x,y]/(x^a,y^b)$ the total-degree grading and write $A_i$ for its degree-$i$
part. For each integer $j\ge 1$, put $q=p^j$ and write

$$
a=u_jq+r_j,\qquad b=v_jq+s_j,\qquad 0\le r_j,s_j<q
$$

with $u_j,v_j$ nonnegative integers.

This node concerns the intermediate step between ranks and individual digits:
which inequalities on the remainders $r_j,s_j$, imposed for every $j\ge 1$, are
necessary and sufficient for all the maps

$$
A_i\longrightarrow A_{i+m},\qquad z\longmapsto (x+y)^m z
$$

to have rank $\min(\dim_K A_i,\dim_K A_{i+m})$ for integers $i\ge 0$ and $m\ge 1$?
The form is fixed even over a finite field. A zero source or target requires rank zero.

## Depends on

- The [field](../../../../Algebra/rings-and-fields/field.md) and its [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) determine the scalars and the moduli.
- The [polynomial ring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), [quotient ring](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) and [quotient grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md) specify the spaces and the product.
- For each [linear map](../../../../Algebra/modules/linear-map.md), take the dimension of its [range](../../../../Algebra/modules/range-linear-map.md).

## Proof depends on

- [Testing strong Lefschetz with the sum of the two variables](strong-lefschetz-iff-x-add-x.md) relates this fixed-form test to the existence of a strong Lefschetz element.

## Expansion

Isolate the remainder inequalities of Proposition 3.6 and the rank calculation that
gives them, keeping the implications in both directions. Specify the conditions on
$u_j$ and $v_j$ for each inequality, including the cases in which one or both
quotients vanish. The subsequent conversion of those tests to individual digits is
a separate step.

## Sources

- Lisa Nicklasson, [*The strong Lefschetz property of monomial complete intersections in two variables*](https://doi.org/10.1007/s13348-017-0209-3), *Collectanea Mathematica* **69** (2018), no. 3, 359–375. Numbering in [arXiv:1703.07970v1](https://arxiv.org/abs/1703.07970v1): Definition 2.1 and Theorem 2.2, p. 2; Proposition 3.6, p. 6 (not read; unverified).
