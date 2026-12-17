# Epi algebras defined by multiplication on the tensor square

Let $R$ be a commutative semiring with identity and let $A$ be an associative unital $R$-algebra, with no commutativity assumption on $A$. Multiplication in $A$ induces an $R$-linear map

$$\mu:A\otimes_R A\longrightarrow A,\qquad a\otimes b\longmapsto ab.$$

The algebra $A$ is **epi over $R$** if this linear map is injective.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 04VN](https://stacks.math.columbia.edu/tag/04VN), Lemma 10.107.1, tensor-square characterization for commutative rings. Mathlib defines the semiring predicate using injectivity of the linear multiplication map.
- Silvana Bazzoni and Leonid Positselski, [*Matlis Category Equivalences for a Ring Epimorphism*](https://arxiv.org/pdf/1907.04973v1), arXiv:1907.04973v1 (11 July 2019), Introduction, pp. 1–2, for multiplication on the tensor square in the associative ring setting.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.IsEpi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Epi.lean#L27 "Algebra.IsEpi").
