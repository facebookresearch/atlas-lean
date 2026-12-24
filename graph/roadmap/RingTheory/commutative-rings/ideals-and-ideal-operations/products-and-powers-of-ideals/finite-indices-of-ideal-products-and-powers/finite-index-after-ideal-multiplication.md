# Multiplying a finite-index submodule by an ideal

Let $R$ be a commutative ring with identity, $M$ an $R$-module, $I$ an ideal of $R$, and $N$ a finitely generated submodule of $M$. Suppose the quotient ring $R/I$ and the quotient module $M/N$ are both **finite as sets**. Then $M/IN$ is finite as a set, where $IN$ is the submodule consisting of finite sums of elements $ax$ with $a\in I$ and $x\in N$.

The finite generating set is required for $N$, not for $I$; finiteness of the two quotients does not mean merely that they are finitely generated modules.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 1, p. 22, formulas (3)–(4), for the description of a quotient by an ideal times a module as a tensor product with the quotient ring. The finite-index conclusion is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Submodule.finite_quotient_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Index.lean#L39 "Submodule.finite_quotient_smul").
