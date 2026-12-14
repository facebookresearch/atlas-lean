# Parity game algorithms

Algorithms for computing the winning regions of finite parity games, and the limits of the known approaches. Parity
games are solvable in quasipolynomial time, by play summaries (reachability games on a product with one player's statistics, or, with the
opponent's statistics, a strong separating safety automaton of quasipolynomial size), by
progress measures over quasipolynomial universal trees, and by a quasipolynomial variant of the recursive attractor
algorithm; every strong separating safety automaton contains a universal tree, which bounds that use of separating automata from
below. Whether parity games can be solved in polynomial time is open. The games themselves, attractors and
positional determinacy are in [parity games](../parity-games/README.md).

- [Ordered and universal trees](ordered-and-universal-trees/README.md)
- [Progress measures](progress-measures/README.md)

## [Part 1 of 2](part-01/README.md)

- [Separating automata for parity games](part-01/separating-automata-for-parity-games.md)
- [Solving parity games with a separating automaton](part-01/solving-parity-games-with-a-separating-automaton.md)
- [i-sequences and records](part-01/i-sequences-and-records.md)
- [Long i-sequences detect the winner of a positional play](part-01/i-sequences-detect-the-winner-of-positional-plays.md)
- [Records witness i-sequences](part-01/records-witness-i-sequences.md)
- [The record automaton decides parity games](part-01/the-record-automaton-decides-parity-games.md)
- [Parity games are solvable in quasipolynomial time](part-01/parity-games-are-solvable-in-quasipolynomial-time.md)
- [Parity games with few priorities are solvable in polynomial time](part-01/parity-games-with-few-priorities-are-solvable-in.md)
- [Separating automata and universal trees have the same size](part-01/separating-automata-and-universal-trees-have-the-same.md)
- [Quasipolynomial lower bound on separating safety automata](part-01/quasipolynomial-lower-bound-on-separating-safety-automata.md)
- [A quasipolynomial attractor decomposition algorithm](part-01/a-quasipolynomial-attractor-decomposition-algorithm.md)
- [Strategy improvement for parity games](part-01/strategy-improvement-for-parity-games.md)

## [Part 2 of 2](part-02/README.md)

- [Polynomial-time solvability of parity games](part-02/polynomial-time-solvability-of-parity-games.md)
- [Zielonka's recursive parity game solver](part-02/zielonka-solve.md)
- [Correctness of Zielonka's recursive solver](part-02/zielonka-solver-wanted.md)
- [Checking an i-sequence by interval maxima](part-02/is-isequence-iff-interval-sup.md)
- [Characterization of the record threshold](part-02/record-top-eq-iff.md)
- [Recognizing the initial record](part-02/eq-initial-iff.md)
- [Computing the updated entries from the eligible indices](part-02/update-entry-of-eligible.md)
- [When an update declares a win](part-02/declared-win-update-iff.md)
- [Satisfies Parity From iff all Reachable Closed Walks Even](part-02/satisfies-parity-from-iff-all-reachable.md)
- [Accepts iff](part-02/accepts-iff.md)
- [Progress measures are the pre-fixed points of the progress operator](part-02/is-tree-progress-measure-iff-le-and-mono.md)
