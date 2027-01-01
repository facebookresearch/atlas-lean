# A product of linear factors indexed by a multiset

Let $A$ be a commutative ring with identity. To a finite multiset $M$ of elements of $A$, listed with repetitions as $r_1,\ldots,r_n$, assign the polynomial

$$
P_M(T)=\prod_{j=1}^n(T-r_j)\quad\text{in }A[T].
$$

Use one factor $T-r$ for each occurrence of $r$, viewed as a constant polynomial. Here “monic linear factor” refers to this form, not to a degree requirement when $0=1$. The empty multiset gives $P_{\varnothing}=1$. For any two such multisets $M$ and $N$, the map takes addition of multiplicities to multiplication of polynomials: $P_{M+N}=P_M P_N$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (2022), Chapter 5, pp. 78–79, ring convention and the factorization after Remark 5.37(b).
- The Mathlib community, *Mathlib* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.ofMultiset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L1047-L1051) and [AddChar](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/AddChar.lean#L58-L85), for the multiset formulation and its two map laws.
