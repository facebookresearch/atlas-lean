# Emptiness of universal co-Büchi tree automata with qualitative semantics is undecidable

The input consists of a finite alphabet $\Sigma$, a finite state set $Q$, an initial state $q_0\in Q$,
a relation $\Delta\subseteq Q\times\Sigma\times Q\times Q$ and a set $F\subseteq Q$.
Write $U=(Q,q_0,\Delta)$. Its [universal qualitative language](universal-qualitative-language.md)
$L_{\forall}(U,F)$ consists of the full binary trees labelled in $\Sigma$ for which **every** run
visits $F$ only finitely often on **almost every** branch, with respect to fair coin flips.

**Theorem.** No algorithm decides from these finite data whether $L_{\forall}(U,F)=\varnothing$.

## Remarks

The source's claims beyond the statement above.

- Berthon et al. give an exponential-time emptiness test for alternating **Büchi** tree automata
  with qualitative semantics (Theorem 3.7), and recall decidability for nondeterministic parity
  tree automata with this semantics (§1, Related Work).
- They deduce two undecidability results: for the monadic second-order theory of the infinite binary
  tree extended by a quantifier over almost all paths (§5.1, Theorem 5.1), and for emptiness of
  alternating tree automata with non-zero semantics (§5.2, Theorem 5.2).

## Depends on

- [Labelled infinite binary trees](infinite-tree-automata-model/tree.md)
- [Tree automaton data](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md)
- [Runs on a tree](infinite-tree-automata-model/buchi-tree-automata/is-run.md)
- [Fair coin product measure](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-products-in-compact-groups/coin-measure.md)
- [Universal qualitative co-Büchi language](universal-qualitative-language.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of almost-sure emptiness for simple co-Büchi word automata](simple-co-buchi-word-emptiness.md)
- [The reduction from words to universal trees preserves nonemptiness](word-to-universal-tree-nonemptiness.md)

## Sources

- R. Berthon, N. Fijalkow, E. Filiot, S. Guha, B. Maubert, A. Murano, L. Pinault, S. Pinchinat, S. Rubin and O. Serre,
  [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
  *ACM Transactions on Computational Logic* 22(1), article 7, 2020. Numbering of arXiv:2002.03664v2:
  §§2 and 2.5, Theorem 4.2 and its proof (pp. 18–19); §1 and Theorems 3.7, 5.1 and 5.2 for the remarks.
