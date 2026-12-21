# A digit criterion for strong Lefschetz in two variables

Fix a field $K$ of characteristic $p>2$ and integers $a,b\ge 2$. Give $A=K[x,y]/(x^a,y^b)$ the grading in which $x$ and $y$ have degree one. Denote its degree-$i$ component by $A_i$. The **strong Lefschetz property** asks for one $L\in A_1$ such that for every $i\ge0$ and $m\ge1$ the multiplication map

$$
A_i\longrightarrow A_{i+m},\qquad u\longmapsto L^m u
$$

has rank $\min(\dim_K A_i,\dim_K A_{i+m})$, that is, is injective or surjective.

Expand $a=\sum_{j=0}^{k}a_jp^j$ and $b=\sum_{j=0}^{l}b_jp^j$ with digits from $0$ to $p-1$ and nonzero leading digits $a_k,b_l$. Swap the roles of $a,b$ if needed so that $k\le l$.

**Theorem.** In each of the following cases $A$ has the strong Lefschetz property exactly when the indicated condition holds:

1. **Both exponents below $p$.** The condition is $a+b\le p+1$.
2. **$a<p\le b$.** The condition is $a\le 1+\min(b_0,p-b_0)$.
3. **Both exponents at least $p$.** All of the following are required:
   - Each of $a_0$ and $b_0$ belongs to $\{(p-1)/2,(p+1)/2\}$; their choices need not agree.
   - At every index $1\le j<k$, the digits satisfy $a_j=b_j=(p-1)/2$.
   - At index $k$, one has $a_k+b_k\le p-1$. Only when $l>k$ must one also have $b_k\ge a_k$.

In the third case the digits $b_j$ above index $k$ have no further restrictions beyond the expansion conventions.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) supplies the scalars; $p$ is the characteristic of $K$, not its cardinality.
- In the ring of [Multivariate polynomials and their coefficients](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md), the two homogeneous generators define a [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md); its [Quotient Grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md) defines the spaces $A_i$.
- [A finite-dimensional algebra over a field is Artinian](../finite-dimensional-algebra-artinian.md) applies since the monomials $x^u y^v$ with $0\le u<a$ and $0\le v<b$ give a $K$-basis of $A$.
- The maps tested are $K$-linear as in [Linear map](../../../../Algebra/modules/linear-map.md); their rank is the dimension of the [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md).
- [Digits and numeration systems](../../../../NumberTheory/digits-numeration/README.md) provides the positional notation, with index zero for the units digit.

## Proof depends on

- Theorem 2.2 allows the test form to be fixed as $x+y$ for this monomial quotient, without assuming that the field is infinite.
- Proposition 3.6 expresses the rank condition as inequalities on the remainders of $a$ and $b$ modulo each $p^j$ for $j\ge1$; reading these inequalities from the lowest digit upward gives the three cases.

## Expansion

Formalize Nicklasson’s Theorem 3.2, with the same linear form for every degree and power in the strong Lefschetz condition and with the extra leading-digit inequality only in the unequal-length case.

## Sources

- Lisa Nicklasson, [*The strong Lefschetz property of monomial complete intersections in two variables*](https://doi.org/10.1007/s13348-017-0209-3), *Collectanea Mathematica* **69** (2018), no. 3, 359–375, Zbl 1423.13083. Locators for [arXiv:1703.07970v1](https://arxiv.org/abs/1703.07970v1): Definition 2.1 and Theorem 2.2 on p. 2; Theorem 3.2 on p. 5; Proposition 3.6 on p. 6; proof of Theorem 3.2 on pp. 9–10.
- Related: [Higher Hessians detect strong Lefschetz elements](https://github.com/facebookresearch/atlas-lean/blob/2ba2e8a61b0f46ed8b69f87703cb99f52f6b27ee/graph/roadmap/Algebra/polynomials/mixed-partial-derivatives-of-polynomials/higher-hessian-lefschetz-test/strong-lefschetz-elements.md) tests a linear form in a characteristic-zero apolar algebra, rather than testing the exponents in this positive-characteristic quotient.
