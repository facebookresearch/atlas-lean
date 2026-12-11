# The coefficient map for multiplying two generic monic polynomials

Fix a commutative ring $R$ with identity and nonnegative integers $n=m+k$. Set $C=R[a_0,\ldots,a_{n-1}]$, $B=R[b_0,\ldots,b_{m-1}]$ and $D=R[c_0,\ldots,c_{k-1}]$. In $(B\otimes_R D)[X]$ form

$$G=X^m+\sum_{i<m}(b_i\otimes1)X^i,\qquad H=X^k+\sum_{j<k}(1\otimes c_j)X^j.$$

The factorization map is the $R$-algebra homomorphism $C\to B\otimes_R D$ taking $a_i$ to the coefficient of $X^i$ in $GH$. Its direction is from the coefficient ring of the product to that of the two factors.

## Related results

- [A monic polynomial with independent coefficients](universal-monic-polynomial.md)
- [Algebra maps classify monic polynomials with a prescribed degree slot](monic-polynomial-parameters.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00SQ](https://stacks.math.columbia.edu/tag/00SQ), first two displays for the multiplication of generic monic coefficient lists over the integers. The pinned map is over any commutative ring and permits empty lists.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.universalFactorizationMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean#L129 "MvPolynomial.universalFactorizationMap").
