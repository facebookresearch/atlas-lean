# Finitely generated test ideals suffice for purity

Fix an ideal $I$ in a commutative ring $R$ with identity. Suppose that every finitely generated ideal $J$ of $R$ satisfies $I\cap J=IJ$. Then $R/I$ is flat over $R$, that is, $I$ is pure. The finite-generation hypothesis applies to the test ideals $J$, not to the fixed ideal $I$.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 04PS](https://stacks.math.columbia.edu/tag/04PS), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Lemma 10.108.2, implication (3) to (1).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.Pure.of_inf_eq_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Pure.lean#L82 "Ideal.Pure.of_inf_eq_mul").
