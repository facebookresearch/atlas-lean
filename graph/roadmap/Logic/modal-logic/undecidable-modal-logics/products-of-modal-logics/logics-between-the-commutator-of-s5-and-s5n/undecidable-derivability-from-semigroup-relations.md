# Derivability from some fixed finite set of semigroup equations is undecidable

There are $k, m \in \mathbb{N}$ and terms $p_0, \dots, p_m, q_0, \dots, q_m \in T_k$ such that the set of pairs $(r, s) \in T_k \times T_k$ for which $r \approx s$ is derivable from $p_0 \approx q_0, \dots, p_m \approx q_m$ using the associative law, as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md), is undecidable.

The page assumes that pairs of terms of $T_k$ are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair and, if it does, the pair. A set of pairs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source's claims beyond the statement above. Maddux recalls the well-known unsolvability of the word problem for semigroups, and more precisely that $p_0, \dots, p_m, q_0, \dots, q_m$ can be chosen so that no algorithm decides (W0), or equivalently (W1), as $r$ and $s$ vary, that is, that some finitely presented semigroup has an unsolvable word problem; he cites p. 98 of his reference [1], M. Davis, *Computability and Unsolvability*, McGraw-Hill, 1958 (Maddux, pp. 312 and 315). Poonen recalls that Post and A. Markov proved, before the corresponding result for finitely presented groups, that some finitely presented semigroup has an undecidable word problem (Poonen, §6.2, p. 8). The sources fix no coding of terms; the page adds the coding and reads the absence of an algorithm as the absence of a deciding multi-stack machine.

## Depends on

- [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Neither source read proves the statement: Maddux cites Davis, *Computability and Unsolvability* (McGraw-Hill, 1958), p. 98, and Poonen credits E. L. Post, *Recursive unsolvability of a problem of Thue* (*J. Symbolic Logic* 12, 1947, pp. 1–11), and A. A. Markov (*Doklady Akad. Nauk SSSR* 58, 1947, and 77, 1951) and says that one proof goes through the undecidable word problem of semi-Thue systems and, ultimately, the halting problem. A good expansion adds a page for such a proof, on a settled source read in full, and lists it under `## Proof depends on`, with [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md) for the final step. Leads: [Some finite Thue system has an undecidable word problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-eqv-gen.md), proved in Lean for words and rules that may be empty, with its step [A single-tape machine halts iff its start word is Thue equivalent to the halting word](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/tm0-halts-on-iff-eqv-gen.md); the semigroup form needs a Thue system with [nonempty sides](../../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md) and nonempty words. A further lead is G. S. Tseitin's seven-relation semigroup with undecidable word problem (*Trudy Mat. Inst. Steklov.* 52, 1958), for which #31031 proposes a page.

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 312 (the word problem for semigroups) and p. 315 (the reference to Davis).
- B. Poonen, "Undecidable problems: a sampler", in J. Kennedy (ed.), *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241, [doi:10.1017/CBO9780511756306.015](https://doi.org/10.1017/CBO9780511756306.015); read as [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), whose section numbering and page numbers are used: §6.2, p. 8 (Post and Markov on finitely presented semigroups, and the proof through semi-Thue systems).
