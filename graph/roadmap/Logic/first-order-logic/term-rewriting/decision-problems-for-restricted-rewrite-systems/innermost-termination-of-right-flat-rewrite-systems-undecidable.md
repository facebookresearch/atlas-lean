# Innermost termination of right-flat rewrite systems is undecidable

Whether a finite right-flat term rewriting system, one whose rules have right-hand sides of height at most one, is innermost terminating is undecidable.

**Theorem (Barguñó, Godoy, Huntingford and Tiwari).** For a finite signature $\Sigma$, let $T(\Sigma, X)$ be the set of terms over $\Sigma$ and the set $X = \{x_0, x_1, \dots\}$ of variables. Then the set of pairs $(\Sigma, R)$ of a finite signature $\Sigma$ and a finite [right-flat term rewriting system](right-flat-term-rewriting-system.md) $R$ over $\Sigma$ such that $R$ is [innermost terminating](innermost-rewriting-and-innermost-termination.md) on $T(\Sigma, X)$ is not decidable (Theorem 8.3 of the source).

The page assumes that the variables are $x_0, x_1, \dots$, one for each natural number, that the function symbols of every signature are taken from a fixed set $\{g_0, g_1, \dots\}$, one for each natural number, and that the pairs $(\Sigma, R)$, with $\Sigma$ given by its symbols and their arities, are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair and, if it does, the pair. A set of pairs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states Theorem 8.3 (p. 19) for right-flat term rewrite systems without fixing a set of variables, a supply of function symbols or a coding of instances, and notes that the signature of a system is often left implicit (Section 2, p. 3). The page fixes the variables $x_0, x_1, \dots$, the function symbols $g_0, g_1, \dots$ and the bidirectional computable coding above, takes the finite signature as part of each instance, and reads decidability as decidability by a multi-stack machine. Section 3 (p. 5, proof of Lemma 3.1) observes that enlarging or shrinking a signature by function symbols absent from the rewrite rules leaves non-termination unaffected.

The source's claims beyond the statement above. Starting from a fixed input term, both general and innermost termination can be decided for any right-flat rewrite system taken modulo a permutative equational theory, which yields semi-decidability of the corresponding non-termination questions (Theorem 4.10, p. 10). By contrast, when every rule is shallow (in particular, when the system is flat), an algorithm can decide whether all innermost derivations terminate even modulo permutative equations (Section 5, Theorem 5.2, pp. 10-12). The Remark following Theorem 8.3 (p. 19) also cites M. Bezem, J. W. Klop and R. de Vrijer (eds.), *Term Rewriting Systems*, Cambridge Tracts in Theoretical Computer Science 55, Cambridge University Press, 2003, Definition 5.3.6 (not read; unverified), for the undecidability of general termination for term rewriting systems.

## Depends on

- [Right-flat term rewriting system](right-flat-term-rewriting-system.md)
- [Innermost rewriting and innermost termination](innermost-rewriting-and-innermost-termination.md)
- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The right-flat term rewriting system of a Post correspondence instance](right-flat-trs-of-a-pcp-instance.md)
- [A Post correspondence instance has a solution if and only if its right-flat rewrite system is not innermost terminating](pcp-solution-iff-right-flat-trs-not-innermost-terminating.md)
- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [The nonempty-words test is primitive recursive](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/primrec-nonempty-words-b.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1-20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF (identical to [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3), with the journal's page numbers): Section 2, pp. 3-4 (signatures, term rewrite systems, right-flat systems, innermost rewrite steps and innermost termination), Section 3, p. 5 (independence from unused symbols in the proof of Lemma 3.1), Theorem 4.10, p. 10, Section 5 and Theorem 5.2, pp. 10-12, and Section 8, p. 16 (Post correspondence problem restricted to nonempty strings) and p. 19 (Theorem 8.3, its proof and the following Remark).
