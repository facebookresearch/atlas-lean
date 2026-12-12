# The Rabin–Mostowski parity index problem for infinite-tree automata

Given a regular language $L$ of infinite binary trees (presented by a nondeterministic parity tree automaton) and a finite priority interval $J$, is it decidable whether $L$ is $J$-feasible, that is, recognized by some nondeterministic parity tree automaton whose priorities lie in $J$?

For a finite alphabet $A$, a [parity tree automaton](../../automata-on-infinite-trees/part-02/tree-automata-on-infinite-trees.md) assigns each state a natural-number priority from a finite interval $J = [i, j]$; a run on an infinite binary tree is accepting if on every infinite path the extremal priority (highest or lowest, by convention) occurring infinitely often is even. A regular tree language $L \subseteq T^\omega_A$ is *$J$-feasible* if some nondeterministic parity tree automaton with priority range $J$ recognizes $L$. Unlike the case of infinite words, where Büchi automata suffice for all $\omega$-regular languages, the classes of $J$-feasible tree languages form an infinite strict hierarchy called the parity, Mostowski, or Rabin–Mostowski index hierarchy. The *nondeterministic parity index problem* asks for an algorithm deciding, given a parity tree automaton $\mathcal{A}$ and an index $J$, whether $T^\omega(\mathcal{A})$ is $J$-feasible; equivalently, it asks to compute the minimal parity index needed to recognize $T^\omega(\mathcal{A})$.

## Depends on

- [Tree automata on infinite trees](../../automata-on-infinite-trees/part-02/tree-automata-on-infinite-trees.md)

## Proof depends on

None.

## Expansion

This node records an open decision problem. A good expansion adds separate settled pages for: the strictness of the nondeterministic and alternating Mostowski index hierarchies on infinite trees; the correspondence between parity index and alternation depth in the modal $\mu$-calculus; decidable subcases (deterministic input automata, safety/reachability, coBüchi-feasibility, weak feasibility of Büchi languages, game automata, and guidable index); the Colcombet–Löding reduction to uniform universality of distance-parity automata; and the Idir–Lehtinen characterization via parity transduction games, $n$-Strahler numbers of attractor decompositions, and universal trees. This page stays a question until a settling source resolves it.

## What would settle it

Either a terminating algorithm that decides $J$-feasibility for every nondeterministic parity tree automaton $\mathcal{A}$ and every priority range $J$, or a proof that the problem is undecidable (for general $J$ or for a fixed priority range $J$). Solving the problem only for deterministic automata, game automata, guidable index, or a single restricted priority range such as coBüchi does not settle the general problem.

## Status

The cited sources pose the general nondeterministic parity index problem as a major open problem in automata theory in 2025; this page does not certify its present status. Idir and Lehtinen summarize the known decidable special cases (deterministic inputs, safety/reachability, coBüchi-feasibility, weak feasibility of Büchi languages, game automata, and guidable index) and give a parity-game characterization via transduction games, attractor decompositions, and universal trees recovering Colcombet and Löding's reduction.

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:20, doi:10.4230/LIPIcs.ICALP.2025.160: Abstract and Section 1 (definitions of $J$-feasibility and the nondeterministic index problem, known decidable subcases, Colcombet–Löding's reduction, and Theorem 1).
- K. Lehtinen, "Mostowski Index via extended register games", arXiv:2412.16793v1 (2024), <https://arxiv.org/abs/2412.16793>: Abstract (formulation of the Mostowski / Rabin–Mostowski parity index problem and its open status).
