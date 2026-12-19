# The Σ₂ theory of the subword ordering is undecidable

Whether an $\exists^*\forall^*$ sentence about words ordered by the subsequence relation is true is undecidable, even with three variables (in the logic with constants), and even without constants over a fixed alphabet, answering a question of Kuske.

**Theorem (Karandikar and Schnoebelen).** For the [first-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md):

1. the truth problem for the basic logic (with constants for words) is undecidable even for sentences in the $\Sigma_2 \cap \mathrm{FO}^3$ fragment (Theorem 3.1);
2. the truth problem for the pure logic (with $\sqsubseteq$ only) is undecidable even for $\Sigma_2$ sentences, with the alphabet part of the input (Theorem 4.1);
3. there is a fixed alphabet $A$ such that the truth problem for $\Sigma_2$ sentences of the pure logic over $A^*$ is undecidable (Theorem 4.6).

In particular the $\mathrm{FO}^3$ theory of the basic logic is undecidable, whereas its $\mathrm{FO}^2$ theory is decidable; the $\Sigma_1$ theory of the pure logic is decidable (NP-complete), so clauses 2 and 3 are sharp, while with constants already the $\Sigma_1$ theory is [undecidable](sigma-1-theory-of-the-subword-ordering-is.md).

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Regular languages are Σ₂-definable with three variables in the logic of subwords](regular-languages-are-sigma-2-definable-in-subword-logic.md)
- [Short constant words are Σ₂-definable up to renaming and mirroring in the pure logic of subwords](short-constant-words-definable-in-pure-subword-logic.md)
- [A variant of the Post correspondence problem with fixed pairs is undecidable](variant-pcp-with-fixed-pairs-is-undecidable.md)
- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

For clause 1, an instance $(u_1, v_1), \ldots, (u_n, v_n)$ over $\Gamma$ has a solution iff, over the alphabet $\Gamma \cup \{1, \ldots, n\}$, there are words $x \in (1u_1 + \cdots + nu_n)^+$ and $x' \in (1v_1 + \cdots + nv_n)^+$ with equal projections onto $\{1, \ldots, n\}$ and onto $\Gamma$; regular membership is $\Sigma_2 \cap \mathrm{FO}^3$-definable over an enlarged alphabet, and so are projections, which gives a $\Sigma_2 \cap \mathrm{FO}^3$ sentence. For clause 2, the constants of that sentence are replaced by variables pinned down by the formula defining short constant words; mirroring does not change the truth of the sentence. For clause 3, the same encoding applied to the variant problem with fixed pairs has a fixed alphabet, with $w$ encoded through a renamed copy of $\Gamma$.

## Sources

- P. Karandikar and P. Schnoebelen, "Decidability in the logic of subsequences and supersequences", in *35th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2015)*, Leibniz International Proceedings in Informatics 45, Schloss Dagstuhl, 2015, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; read as arXiv:1510.03994v1, <https://arxiv.org/abs/1510.03994v1>: Theorems 3.1, 4.1 and 4.6 of arXiv:1510.03994v1, with Lemmas 3.3, 4.2, 4.3 and 4.5.
