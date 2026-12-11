# Undecidability of positive definability over powerset alphabets

There is no algorithm that, given a finite set $P$ of predicates and a finite automaton recognizing a language $L\subseteq\mathcal P(P)^*$, decides whether $L$ is definable by a positive first-order sentence. Positions carry subsets of $P$, ordered by inclusion: $p(x)$ means that the subset at $x$ contains $p$. The position tests are $x<y$ and $x\leq y$; the syntax allows conjunction, disjunction and both quantifiers, but no negation.

## Depends on

- [Positive first-order logic on words](positive-first-order-logic-on-words.md)
- [Positive first-order definability](is-foplus-definable.md)
- [Regular languages and finite automata](../automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of Turing machine mortality](undecidability-of-turing-machine-mortality.md)
- [Reduction from machine mortality to positive word-language definability](reduction-from-mortality-to-positive-definability.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §2.1, §3.1 (in particular Remark 3.2), and Theorem 6.1 in §6, p. 7:22.
