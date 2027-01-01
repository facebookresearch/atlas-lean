# Strict cut-point emptiness at one half for simple probabilistic automata is undecidable

Let $A$ be a [simple probabilistic word automaton](simple-probabilistic-word-automata.md) over a finite
alphabet $\Sigma$, with finite state set $Q$, a single initial state and final states $F\subseteq Q$.
For $u\in\Sigma^*$, let $P_{A,F}(u)$ be the probability of ending in $F$ after reading $u$.

No algorithm decides, given $A$ and $F$, whether there exists a finite word $u\in\Sigma^*$ such that
$P_{A,F}(u)>1/2$. The comparison is strict and the cut-point is fixed, not part of the input.

## Depends on

- [Probabilistic automata and cut-point languages](../../automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the Post correspondence problem](../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Reduction to the binary alphabet](../../undecidable-problems/post-correspondence-problem/many-one-reducible-pcp-bool.md)

## Expansion

Separate the equality problem in Proposition 1 (whether some word has acceptance probability exactly
$1/2$) from the reduction to strict comparison. The latter needs the simple-automaton and cut-point
restrictions of Theorem 1, not just the intermediate threshold in Proposition 2.

## Sources

- H. Gimbert and Y. Oualhadj, [*Probabilistic Automata on Finite Words: Decidable and Undecidable Problems*](https://hal.science/hal-00456538v3),
  ICALP 2010, pp. 527–538. See HAL hal-00456538v3, Definition 1, §2, Problem 1 and the strict variant
  following it, and §2.1, Definition 2, Problems 2–3, Propositions 1–2 and Theorem 1.
- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen,
  [*Resolving Nondeterminism by Chance*](https://arxiv.org/abs/2504.10234v2), CONCUR 2025, LIPIcs 348,
  article 32. See the full version arXiv:2504.10234v2, pp. 6–7, footnote 2 and the paragraph before
  Lemma 3.3 for the strict cut-point $1/2$.
