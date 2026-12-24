# Computing a polynomial with a given variable-leaf size

Let $F$ be a field, $X$ a finite set of indeterminates, $f\in F[X]$ and $s$ a natural number. An arithmetic formula tree $T$ over $F$ in $X$ **computes $f$ with variable-leaf size $s$** in a given model exactly when $L_{\mathrm{var}}(T)=s$ and the corresponding condition below holds. The count is of variable occurrences in the tree, not distinct variables or gates in a circuit.

- In the division-free model, $T$ uses only $+$, $-$ and $\times$ at internal nodes and its polynomial value is $f$ in $F[X]$.
- In the rational model, $T$ may also use division. It must be valid at every node, and its rational value must equal the image of $f$ in the fraction field $F(X)$.

For the permanent, let $n$ be a natural number and take $X$ to consist of the distinct entries of an $n\times n$ matrix $A=(x_{ij})$ of indeterminates. With $S_n$ the permutations of $\{1,\ldots,n\}$, the target in both models is

$$
f=\operatorname{per}(A)=\sum_{\sigma\in S_n}\prod_{i=1}^n x_{i,\sigma(i)}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Field of fractions](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Embedding in the field of fractions](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)
- [Arithmetic formula trees](arithmetic-formula-trees.md)
- [Variable-leaf count of a formula](variable-leaf-count.md)
- [Polynomial evaluation of a division-free formula](division-free-evaluation.md)
- [Rational evaluation and validity of a formula](rational-evaluation.md)
- [Permanent of a square matrix](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-permanents/the-unsigned-permutation-sum.md)

## Sources

- P. Chatterjee, M. Kumar, A. She and B. L. Volk, [*Quadratic Lower Bounds for Algebraic Branching Programs and Formulas*](https://benleevo.lk/pdf/abp-lower-bound.pdf), Computational Complexity (2022), authors' copy, §§1, 1.3 and the start of §5.2, for polynomial computation by trees and the variable-leaf measure.
- L. Alcock et al., [*Arithmetic Expression Construction*](https://erikdemaine.org/papers/ArithmeticGames_ISAAC2020/paper.pdf), ISAAC 2020, authors' copy, §2.1, lines 192–198, for the operations and use of repeated inputs.
- R. Andrews and A. Wigderson, [*Constant-Depth Arithmetic Circuits for Linear Algebra Problems*](https://arxiv.org/pdf/2404.10839v2), FOCS 2024, arXiv:2404.10839v2, §2.2.1, Definition 2.1 and the following paragraph, for division and formal equality in $F(X)$.
- N. Kayal and R. Saptharishi, [*A selection of lower bounds for arithmetic circuits*](https://www.tcs.tifr.res.in/~ramprasad/assets/pubs/lowerbounds_birk.pdf), in *Perspectives in Computational Complexity* (2014), authors' copy, §1, opening discussion and final remark, for the division-free operations and the symbolic matrix.
- L. Gurvits, [*Van der Waerden/Schrijver-Valiant like Conjectures and Stable (aka Hyperbolic) Homogeneous Polynomials: One Theorem for all*](https://arxiv.org/pdf/0711.3496v2), Electronic Journal of Combinatorics (2008), arXiv:0711.3496v2, §1, p. 2, for the row-indexed permanent sum.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Matrix.permanent_transpose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Permanent.lean#L73-L77 "Matrix.permanent_transpose"), for the change between row and column conventions.
