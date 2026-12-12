# Satisfiability of word equations in nondeterministic linear space

Fix a uniquely decodable encoding of the symbols of a word equation: a letter or variable always uses the same bitstring, and the coded sides determine the pair of symbol strings. Unique decodability alone is not enough: whether a bitstring is a valid code of an equation, where its symbols begin and end, and which of them are letters and which are variables must be computable in space linear in the number of its bits. For an equation $U=V$ over letters $\Gamma$ and variables $\mathcal X$, let $m$ be the number of input bits in that encoding, with the two sides distinguished. The satisfiability problem for these encodings is in $\mathrm{NSPACE}(s)$ with $s(m)=m$: the nondeterministic algorithm LinWordEq uses $O(m)$ work bits and has an accepting computation exactly when some substitution of words over $\Gamma$, possibly empty, for the variables makes the two sides equal. The input need not use a fixed-width code; the bound also applies with a Huffman code of the input symbols in the source's encoding convention.

Before the first phase, the algorithm described here guesses which variables have an empty value and deletes them. If both sides are then empty it accepts; if exactly one side is empty it rejects. An equation without letters is solved by sending every variable to the empty word, and the guess that all of them are empty accepts it. From then on every remaining variable stands for a nonempty word.

Soundness holds for every sequence of guesses. For completeness, before a phase a solution using letters not in the equation can be replaced without changing any lengths by one over the letters of the current equation: send all extra letters to any one letter of the equation. Each full phase uses the alphabet from **before** its block compression, and a sequence of pair partitions that covers all ordered pairs of distinct letters in it. On the appropriate guesses the solution word shortens to length at most $(2|w|+1)/3$. The stopping condition stated for LinWordEq is an equation with both sides of length one. The algorithm guesses when to end the phase; it does not keep a table of all pairs it has covered.

The space proof chooses a branch following the partition strategy. The dependency-interval potential is linear in the input bit size initially, contracts up to an additive linear term between phases, and remains linear between the operations inside a phase. The dependency-interval encoding bound turns the potential bound into a bound on the cost of encoding the equation. These intervals and the unblocked-side sums are used only to prove an adequate branch exists. The algorithm stores the starting alphabet for the phase and its correspondence with current symbols, and uses the Huffman codes for the actual equations, with variables left in their input code. It re-encodes between operations in linear work space and rejects branches that exceed the space cap.

With the standard nonempty-word convention for context-sensitive languages, the satisfiable word-equation language is context-sensitive and so is the unsatisfiable one, using closure under complementation and taking the latter among equation inputs. The linear-space bound improves the $O(n\log n)$-bit recompression bound when $n$ counts symbols under the earlier encoding; it is not a completeness result for a complexity class. The [PSPACE upper bound](word-equation-satisfiability-in-pspace.md) and the [NP-hardness lower bound](word-equation-satisfiability-is-np-hard.md) are separate results.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Nondeterministic space classes](../../../complexity-classes/time-and-space-complexity-classes/nspace.md)

## Proof depends on

- [LinWordEq compression transports solutions](linwordeq-compression-transports-solutions.md)
- [A full LinWordEq phase shortens a solution word](linwordeq-phase-shortens-solution-words.md)
- [A potential bounds the LinWordEq dependency-interval encoding](linwordeq-dependency-encoding-bound.md)
- [The LinWordEq encoding potential contracts across a phase](linwordeq-encoding-potential-contracts.md)
- [LinWordEq can re-encode equations in linear bit space](linwordeq-huffman-reencoding-in-linear-bit-space.md)
- [Huffman's encoded length beats every prefix-free code](../../../../InformationTheory/source-coding/huffman-coding/huffman-encoded-length-optimal-prefix-fr.md)
- [Context-sensitive languages are closed under complementation](../../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/complementation-and-the-lba-problems/context-sensitive-languages-are-closed-under-complementation.md)

## Sources

- Artur Jeż, "Word Equations in Nondeterministic Linear Space", ICALP 2017, LIPIcs 80, Article 95, https://doi.org/10.4230/LIPIcs.ICALP.2017.95, Section 1, Section 2, Theorem 3 and its proof in Section 3.3 (pp. 95:2–95:5, 95:12). Journal version: *Journal of Computer and System Sciences* 123 (2022), 122–142, https://doi.org/10.1016/j.jcss.2021.08.001.
- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3, Section 5, Theorem 2 in the arXiv numbering (the earlier linear-space bound for a fixed number of variables); published in *Journal of the ACM* 63(1), Article 4 (2016), https://doi.org/10.1145/2743014.
