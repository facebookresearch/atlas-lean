# The discriminant of a family as the square of an embedding determinant

Let $L/K$ be finite and separable, and let $\iota:K\hookrightarrow E$ embed $K$ into an algebraically closed field. Let $I$ be a finite set with a specified bijection $j\mapsto\sigma_j$ onto the set of $K$-embeddings $L\hookrightarrow E$. For any family $(b_i)_{i\in I}$ in $L$, define $H_{ij}=\sigma_j(b_i)$. Then

$$\iota\!\left(\operatorname{disc}_{L/K}(b)\right)=(\det H)^2,$$

where the discriminant on the left is the determinant of $(\operatorname{Tr}_{L/K}(b_i b_j))_{i,j\in I}$. Only the index set is matched to the embeddings; the elements $b_i$ need not form a basis.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Proposition 2.26, p. 34, for a basis of a separable extension. The basis assumption and the resulting nonvanishing assertion are not part of the pinned formula for arbitrary families of the indicated size.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Discriminant.lean#L144 "Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two").
