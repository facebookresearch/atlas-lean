/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

# Algorithms

Verified algorithms and data structures, organized roughly by CLRS topic.
Most of it lives under `Lean/`; `Quantum/`, `SAT/`, `Concurrency/` and `CCS/`
hold quantum, satisfiability, concurrent and process-algebra developments.

`Algorithms/Lean` means algorithms implemented as Lean functions, as
opposed to process or machine models elsewhere in the library. Many are
costed with upstream CSLib's `TimeM` monad (`Cslib.Algorithms.Lean.TimeM`);
others are plain uncosted implementations with functional correctness only
(check the module header, e.g. `DataStructures/BallTree.lean` carries no
cost model). Where `TimeM` is used, costs are declared annotations: a
proved bound on declared time is not by itself a machine-runtime or
complexity-class result, and uncosted modules have no declared-time bound
at all. Complexity claims go
through the canonical classes in `MathlibExt/Computability/Complexity`. Topic-first
organization (dropping the `Lean/` level) is the long-term target; paths
are unchanged for now.

## Entry points by subarea

- `Lean/DataStructures/`: binary and d-ary heaps, BST, treap, skip list,
  hash table, union-find, linked lists, queues, stacks, tries.
- `Lean/Sort/`, `Lean/Search/`, `Lean/Selection/`: heap/quick/counting/
  radix/bucket sorts, binary and linear search with a lower bound,
  deterministic quickselect, median of medians, simultaneous minimum and
  maximum, and hire-assistant.
- `Lean/SortingNetworks/`: the 0-1 principle, bitonic, odd-even merge and
  bubble networks, and depth bounds.
- `Lean/DivideAndConquer/`: Karatsuba multiplication and maximum subarray.
- `Lean/Compression/`: run-length encoding.
- `Lean/CSP/`: the AC-3 arc-consistency algorithm.
- `Lean/MDP/`: value iteration and policy iteration for Markov decision
  processes.
- `Lean/Approximation/`: vertex cover, set cover (also weighted), list
  scheduling and metric TSP approximations.
- `Lean/Online/`: ski rental, paging (LRU, FIFO, furthest in future), list
  update and online bipartite matching, with competitive ratios and lower
  bounds.
- `Lean/Parallel/`: work-span scheduling (Brent, greedy schedulers), prefix
  sums and list ranking.
- `Lean/Geometry/`, `Lean/AStar/`: convex hull, closest pair, segment
  intersection; A* search with consistent heuristics.
- `Lean/Graph/`: BFS/DFS, topological sort, SCC, Kruskal, Prim, Dijkstra,
  Bellman-Ford, Floyd-Warshall, Johnson, Edmonds-Karp, transitive closure.
  `Graph/MaxFlowMinCut.lean` proves that Edmonds-Karp computes a maximum flow
  and a minimum cut, and an integral maximum flow, in the sense of MathlibExt's
  `Combinatorics/Graph/MaxFlowMinCut.lean` (which keeps the general theorem).
  The [Hamiltonian-cycle modules][atlas-hamiltonian-cycle] in Atlas provide a verifier with
  a polynomial bound on declared `TimeM` time (`verifyHamiltonianCycle_time_le`),
  used by the complexity development; no canonical `IsPolyTime` result for
  it exists yet. It is not a graph algorithm in the CLRS sense.
- `Lean/DynamicProgramming/`, `Lean/Greedy/`: rod cutting, knapsack, LCS,
  edit distance, matrix chain, optimal BST; Huffman, interval scheduling,
  offline caching.
  `Lean/Greedy/HuffmanPrefixFree.lean` extends Huffman optimality from full
  trees to every binary code that is prefix-free on the input's symbols.
- `Lean/Matching/`: Gale-Shapley deferred acceptance, with at most `n²`
  proposals, stable in the sense of MathlibExt's
  `Combinatorics/Matching/GaleShapley.lean` (which keeps the existence theorem),
  proposer-optimal and receiver-pessimal.
- `Lean/StringMatching/`: naive, Rabin-Karp, KMP, Boyer-Moore, Z-algorithm,
  finite-automaton matcher, and a verified matcher for prefix patterns with `*`
  wildcards and an end anchor.
- `Lean/Matrix/` (including Strassen), `Lean/Fourier/`, `Lean/NumberTheory/`,
  `Lean/Numerical/`, `Lean/Random/` (random permutation and expected costs),
  `Lean/Circuit/Verification.lean`. Algebraic circuit complexity lives in
  the sibling `Complexity/Algebraic/` area.
- `Lean/GameTree/`: alpha-beta pruning, proved to return the minimax value,
  with a leaf-evaluation cost model.
- `SAT/`: decision procedures over the CNF representation in
  `Logics/Propositional/CNF/`, each proved sound and complete: DPLL
  (`SAT/DPLL/`), Davis-Putnam variable elimination, Horn
  satisfiability through the least model, and 2-SAT through the implication
  graph; plus the Tseitin transformation (equisatisfiable, linear size).
  Legacy module paths under `AutomatedReasoning/` remain as shims.
- `Quantum/Grover/`: Grover search.
  `Quantum/Shor/` holds the classical post-processing step of Shor's algorithm
  and the period-finding outcome bound (`OutcomeBound.lean`): the period-finding
  state, the quantum Fourier transform applied to it, and the exact outcome
  probabilities when the period divides `q`. It does not formalize an
  end-to-end quantum circuit.
- `Concurrency/`: Lamport's bakery algorithm (mutual exclusion and starvation
  freedom), the banker's algorithm, deadlock and its detection, and dining
  philosophers. Banker safety is complete reducibility with
  requests equal to remaining needs and a duplicate-free pending list.
  `Banker.lean`'s `System.toDetectionState` and `System.safeSeq_iff_reduces`
  bridge the safety and deadlock-detection models; the safety check also
  requires duplicate-freeness.
- `CCS/`: the alternating-bit and go-back-n protocols in the recursive CCS of
  `Languages/CCS/`, checked by finite-state weak-bisimulation certificates.

Tests and executable examples live in `CSLibExtTest/Algorithms/`.

[atlas-hamiltonian-cycle]: https://github.com/facebookresearch/atlas-lean/tree/425d49217fd4d49991ef60b101bf3b05105537df/CSLibExt/Algorithms/Lean/Graph/HamiltonianCycle
