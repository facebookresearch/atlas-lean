# The Σ₂ theory of the subword ordering is undecidable

Truth in the subsequence ordering is undecidable for $\Sigma_2$ sentences, even in the three-variable fragment when word constants are allowed, and even over a fixed alphabet when no constants are allowed. This answers a question of Kuske. The three-variable bound applies to formulas as written, without converting them to prenex form.

**Theorem (Karandikar and Schnoebelen).** For the [first-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md):

1. the truth problem for the basic logic (with constants for words) is undecidable even for sentences in the $\Sigma_2 \cap \mathrm{FO}^3$ fragment (Theorem 3.1);
2. the truth problem for the pure logic (with $\sqsubseteq$ only) is undecidable even for $\Sigma_2$ sentences, with the alphabet part of the input (Theorem 4.1);
3. there is a fixed alphabet $A$ such that the truth problem for $\Sigma_2$ sentences of the pure logic over $A^*$ is undecidable (Theorem 4.6).

In particular the $\mathrm{FO}^3$ theory of the basic logic is undecidable, whereas its $\mathrm{FO}^2$ theory is decidable; the $\Sigma_1$ theory of the pure logic is decidable (NP-complete), so clauses 2 and 3 are sharp, while with constants already the $\Sigma_1$ theory is [undecidable](sigma-1-theory-of-the-subword-ordering-is.md).

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Post correspondence reduces to three-variable Σ₂ truth with word constants](pcp-reduction-to-basic-subword-logic.md)
- [Bounded words can be named up to renaming and reversal](pure-subword-naming-up-to-reversal.md)
- [Undecidability of prefix correspondence with fixed tiles](fixed-tiles-prefix-correspondence-undecidable.md)
- [Prefix correspondence with fixed tiles reduces to pure Σ₂ truth over a fixed alphabet](fixed-prefix-pcp-reduction-to-pure-subword-logic.md)

## Sources

- P. Karandikar and P. Schnoebelen, "Decidability in the logic of subsequences and supersequences", in *35th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2015)*, Leibniz International Proceedings in Informatics 45, Schloss Dagstuhl, 2015, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; read as arXiv:1510.03994v1, <https://arxiv.org/abs/1510.03994v1>: Theorems 3.1, 4.1 and 4.6 of arXiv:1510.03994v1, with Lemmas 3.3, 4.2, 4.3 and 4.5.
