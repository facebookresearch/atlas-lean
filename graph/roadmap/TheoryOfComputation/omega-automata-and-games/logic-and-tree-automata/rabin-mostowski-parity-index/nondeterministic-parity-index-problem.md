# The Rabin–Mostowski parity index problem for infinite-tree automata

Under the default state-labeled max-parity model (allowing partial transition relations) of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), given a regular language $L$ of [infinite binary trees](../../automata-on-infinite-trees/infinite-tree-automata-model/tree.md) over a finite nonempty alphabet $\Sigma$ (presented by a nondeterministic parity tree automaton $\mathcal{A}$) and a finite priority interval $J = [i, j] \subseteq \mathbb{N}$, is it decidable whether $L$ is $J$-feasible, that is, recognized by some state-labeled nondeterministic parity tree automaton whose priorities lie in $J$?

Equivalently, the *nondeterministic parity index problem* (also called the *Mostowski* or *Rabin–Mostowski parity index problem*) asks for an algorithm that, given a nondeterministic parity tree automaton $\mathcal{A}$, computes the set of all minimal normalized Mostowski parity indices $[i, j]$ ($i \in \{0, 1\}$, minimal under $\sqsubseteq$) for which $L(\mathcal{A})$ is $[i, j]$-feasible. Unlike the case of infinite words, where nondeterministic Büchi automata suffice for all $\omega$-regular languages, the [nondeterministic Mostowski index hierarchy](strictness-of-nondeterministic-mostowski-hierarchy.md) on infinite binary trees is infinite and strict, and so is the [alternating Mostowski index hierarchy](strictness-of-alternating-mostowski-hierarchy.md).

## Depends on

- [Tree](../../automata-on-infinite-trees/infinite-tree-automata-model/tree.md)
- [Is Recognizable](../../automata-on-infinite-trees/infinite-tree-automata-model/is-recognizable.md)
- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

None.

## What would settle it

Either a terminating algorithm that decides $J$-feasibility for every nondeterministic parity tree automaton $\mathcal{A}$ and every priority index $J$, or a proof that the problem is undecidable (for general $J$ or for a fixed priority index $J$). Solving the problem only for [deterministic input automata](decidability-of-nondeterministic-index-for-deterministic-automata.md), [safety or reachability](decidability-of-safety-and-reachability-feasibility.md), [co-Büchi feasibility](decidability-of-cobuchi-feasibility.md), [weak feasibility of Büchi languages](decidability-of-weak-feasibility-for-buchi-languages.md), [game automata](decidability-of-index-problems-for-game-automata.md), or [guidable index](decidability-of-guidable-parity-index.md) does not settle the general problem, nor do reductions to open problems such as the [Colcombet–Löding reduction](colcombet-loding-reduction-to-uniform-universality.md) or the characterizations via [parity transduction games](parity-index-via-transduction-games.md), [$n$-Strahler numbers of attractor decompositions](parity-index-via-n-strahler-attractor-decompositions.md), and [universal trees](parity-index-via-universal-trees.md).

## Status

In 2025, Idir and Lehtinen posed the general nondeterministic parity index problem as a major open problem in automata theory (ICALP 2025, Abstract and Section 1, pp. 160:1–160:4, and Section 6, p. 160:16); this page does not certify its present status beyond that date. Settled partial results include decidability for deterministic input automata, safety and reachability, co-Büchi feasibility, weak feasibility of Büchi languages, game automata, and guidable index, together with the Colcombet–Löding reduction to uniform universality of distance-parity automata and the Idir–Lehtinen characterizations via parity transduction games, attractor decompositions, and universal trees.

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Abstract, Section 1, pp. 160:1–160:4, and Section 6, p. 160:16 (formulation of $J$-feasibility and the nondeterministic parity index problem, open status in 2025, summary of decidable subcases, and Theorems 1–3).
- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 5.1, pp. 81–84 (formulation of the parity index problem for nondeterministic tree automata and overview of known subcases).
- O. Idir and K. Lehtinen, "Mostowski Index via extended register games", arXiv:2412.16793v1, 21 December 2024, <https://arxiv.org/abs/2412.16793v1> (unrefereed preprint; PDF heading titled *Revisiting the parity index hierarchy of tree automata: an informal note*): Abstract and Section 1, pp. 1–2 (formulation of the Mostowski / Rabin–Mostowski parity index problem and its open status).
