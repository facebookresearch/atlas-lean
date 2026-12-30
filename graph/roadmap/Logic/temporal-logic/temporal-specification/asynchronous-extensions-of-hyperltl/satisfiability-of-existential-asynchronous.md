# Satisfiability of existential asynchronous HyperLTL is Σ¹₁-complete

Satisfiability of asynchronous HyperLTL sentences whose trajectory quantifier is existential is Σ¹₁-complete, the same degree as satisfiability of synchronous HyperLTL.

**Theorem (Regaud and Zimmermann).** The satisfiability problem for E-AHLTL, the [asynchronous HyperLTL](asynchronous-hyperltl.md) sentences whose trajectory quantifier is $\mathsf E$, is $\Sigma^1_1$-complete (Theorem 2 of the source). For A-AHLTL, satisfiability is $\Sigma^1_1$-hard and in $\Sigma^1_2$ (Theorem 3).

Here $\Sigma^1_1$ is the [analytical class $\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md), the class of sets of natural numbers definable by an arithmetic formula preceded by a block of existential quantifiers over functions $\mathbb N \to \mathbb N$, and a problem is $\Sigma^1_1$-hard if every $\Sigma^1_1$ set many-one reduces to it by a computable function. $\Sigma^1_2$ is the class of sets of natural numbers definable by an arithmetic formula preceded by a block of existential quantifiers over functions $\mathbb N \to \mathbb N$ followed by a block of universal ones, and a problem is $\Sigma^1_2$-hard if every $\Sigma^1_2$ set many-one reduces to it by a computable function.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)
- [HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-sigma-1-1-completeness.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on


- [Countable submodels for asynchronous HyperLTL](countable-ahltl-submodels.md)
- [Arithmetic consistency of asynchronous temporal truth tables](ahltl-temporal-truth-table.md)
- [HyperLTL embeds into existential asynchronous HyperLTL](hyperltl-into-existential-ahltl.md)

## Expansion

*Upper bounds.* The countable-submodel theorem and the arithmetic consistency check for an individual truth table supply two ingredients. The uniform sentence-level encoding must still combine a set-of-naturals code for an enumeration of the nonempty trace model, codes for the trace Skolem functions, and codes for trajectories and tables. In the existential fragment the trajectory witness may depend on the complete trace assignment. The arithmetic check must verify the codes and require the matrix to be true at position zero with zeroed pointers for every assignment consistent with the Skolem functions. For the universal fragment, the remaining encoding uses universal quantification over both the trajectory and the table, testing truth when the table satisfies its consistency conditions; the existence and uniqueness of the correct table justify this test.

*Lower bounds.* The existential embedding and the existing synchronous HyperLTL hardness theorem give the existential lower bound. For the universal lower bound, the guarded implication in the proof of Theorem 3 still needs a condition ensuring that a trajectory can satisfy its guard. If the fresh proposition is constant on all traces, the guard is false on every trajectory, so the displayed implication alone does not reflect synchronous satisfiability.

*Analytical hierarchy.* Section 2.2 defines $\Sigma^1_1$ and $\Sigma^1_2$. A general reference page must still account for the levels $\Sigma^1_n$ and $\Pi^1_n$ and for hardness and completeness under computable many-one reductions.

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 183–199, <https://doi.org/10.4204/EPTCS.454.13>; read as arXiv:2606.06091v2, <https://arxiv.org/abs/2606.06091v2>: Theorems 1, 2 and 3 with their proofs (Section 3) and Remark 2.
