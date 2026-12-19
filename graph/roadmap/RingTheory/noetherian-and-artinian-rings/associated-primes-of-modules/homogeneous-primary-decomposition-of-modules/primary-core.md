# The homogeneous part of a primary submodule is primary

Let $R=\bigoplus_{i\ge0}R_i$ be a Noetherian commutative ring with identity, and let $M=\bigoplus_{j\in\mathbb Z}M_j$ be a finitely generated $R$-module with $R_iM_j\subseteq M_{i+j}$. Suppose $Q$ is a primary submodule of $M$. Form the submodule

$$Q^*=\operatorname{span}_R\!\left(\bigcup_{j\in\mathbb Z}(Q\cap M_j)\right).$$

Then $Q^*$ is primary in $M$. The input $Q$ need not be homogeneous: the generators used for $Q^*$ are the elements **already in** $Q$ that lie in a single degree, not all components of arbitrary elements of $Q$. Here a submodule $U$ is primary when the quotient $M/U$ has exactly one associated prime, where an associated prime is the annihilator of a nonzero element of that quotient.

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Graded Module Cat](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md), for the compatible module grading over a nonnegatively graded ring.
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../lasker-noether-theorem.md), for the primary-submodule criterion in its statement.
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the element-annihilator convention for associated primes over a Noetherian ring.

## Proof depends on

- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../lasker-noether-theorem.md), for the test using a scalar times an element outside a primary submodule.
- [Graded Module Cat](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md), for the finite expansion of a module element into its homogeneous components.
- [Quotient module](../../../../Algebra/modules/quotient-module.md), applied to both $M/Q$ and $M/Q^*$.
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md), applied to the annihilator of the entire quotient; membership means that one power kills the whole quotient.

## Expansion

Supply the homogeneous-pair test (20.24) for the proper homogeneous submodule $Q^*$. For homogeneous vectors, membership in $Q^*$ is equivalent to membership in $Q$. The solution to (20.26) uses this to compare nilpotent scalars on the two quotients: for a homogeneous scalar $x$, if no power of $x$ kills $M/Q^*$, then for each $e\ge1$ some homogeneous vector $m_e$ satisfies $x^e m_e\notin Q$. The witness may depend on $e$. The ordinary primary test (18.4) can then be applied to $Q$.

## Related results

- [Testing membership in a submodule one degree at a time](https://github.com/facebookresearch/atlas-lean/blob/eb6df8d2bbb7bbbc22fea9192be0a94b6ecb003d/graph/roadmap/Algebra/graded-structures/homogeneous-submodules-and-subsemirings/submodule-membership.md), for testing membership by homogeneous components.
- [The homogeneous core of an ideal](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/homogeneous-core.md), for the analogous construction on ideals rather than submodules.

## Sources

- The preservation of primariness is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Exercise (20.26), p. 122. The hypotheses here are those in the restatement with its solution on p. 229: the graded ring is Noetherian and the graded module is finitely generated. Grading conventions: (20.1), p. 116; the primary-submodule convention: (18.1), p. 106.
