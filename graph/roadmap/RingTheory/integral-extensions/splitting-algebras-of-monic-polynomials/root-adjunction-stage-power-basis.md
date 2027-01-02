# A power basis for one root-adjunction stage

**Lemma (cf. Ekedahl–Laksov, proof of Proposition 1.10, p. 5, with corrections).** Let $A$ be a commutative ring with identity and $f\in A[T]$ a monic polynomial of degree $n\geq 1$. In the construction of its splitting algebra by successive adjunction, fix $1\leq i\leq n$. Write $A_i$ for the ring after adjoining the roots labeled $n$ down through $i+1$, with $A_n=A$. Let $f_i\in A_i[T]$ be the remaining monic factor of degree $i$. Put $A_{i-1}=A_i[T]/(f_i)$ and let $u_i$ be the class of $T$ in this quotient. Then $A_{i-1}$ is free as an $A_i$-module with basis $\{u_i^m:0\leq m<i\}$.

The printed proof places the coefficients of $f_i$ in $A$ and gives rank $n$, with powers through $u_i^{n-1}$. The construction in §1.7 (pp. 4–5) instead places the coefficients in $A_i$. The stage has rank $i$, with exponents below $i$, in agreement with the bounds in the statement of Proposition 1.10 (p. 5).

## Depends on

- [The splitting algebra by successive adjunction of roots](successive-adjunction.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.7, pp. 4–5, for the residual polynomial and quotient at each stage; §1.10, Proposition and proof, p. 5, for the exponent bounds and the stage power basis with the corrections noted above.
