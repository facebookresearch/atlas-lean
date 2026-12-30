# Universality of nearly-deterministic pushdown automata on nonempty words is undecidable

No algorithm decides, given a [nearly-deterministic pushdown automaton](nearly-deterministic-pushdown-automata.md) $A$ over an alphabet $\Sigma$ together with sets $\delta_1$ and $\delta_2$ as in the definition, whether $A$ accepts every nonempty word over $\Sigma$, that is, whether $L(A) = \Sigma^+$. That is, no set of codes [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) contains the code of every such input $(A, \delta_1, \delta_2)$ with $L(A) = \Sigma^+$ and the code of no such input with $L(A) \neq \Sigma^+$.

The page assumes that letters, stack symbols and states are drawn from fixed countably infinite sets, and that alphabets, automata and the other finite objects of the problems here are coded by natural numbers through a Gödel numbering that is computable in both directions.

## Depends on

- [Nearly-deterministic pushdown automata](nearly-deterministic-pushdown-automata.md)
- [Edit distance from one language to another](edit-distance-between-languages.md), for the model of pushdown automata and their languages
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../equivalence-of-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md), the problem reduced from
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md), whose runs the constructed automata check
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The statement for nonempty words and its proof are derived here. A good expansion links a source that proves it, or states the steps of the proof given in the commit message that added this page as pages of their own and links them under Proof depends on.

## Sources

- Krishnendu Chatterjee, Thomas A. Henzinger, Rasmus Ibsen-Jensen and Jan Otop, "Edit Distance for Pushdown Automata", *Logical Methods in Computer Science* 13(3), 2017, paper 23, doi:[10.23638/LMCS-13(3:23)2017](https://doi.org/10.23638/LMCS-13(3:23)2017), read as arXiv:1504.08259v4 ([arXiv](https://arxiv.org/abs/1504.08259v4)), which is the typeset article, with its page numbers. It supplies the definition and states the lemma, for $\Sigma^*$ and without proof (Definition 5.1 and Lemma 5.2, Section 5, p. 22); the statement for nonempty words and the proof are derived here.
