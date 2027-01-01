# One-way puzzles

**One-way puzzles** (Khurana and Tomer, Definition 3.2), specified as a predicate on
sampler/verifier pairs: the verifier `V` (on puzzle and key) is computable, a quantum
polynomial-time sampler on `1^n` produces classical puzzle/key pairs, honest verification fails
with negligible probability, and every non-uniform polynomial-size quantum adversary family with
quantum advice states (`QuantumAdviceAdversary`) produces an accepted key from the puzzle with
negligible probability. The advice states are pure state vectors; the source's advice states may
be mixed. This records the definition without asserting existence of one-way puzzles.

It differs from `oneWayPuzzle` in two ways, both following the source: the adversaries also
receive quantum advice states, and the verifier is required to be computable (the source's
verifier is an unbounded algorithm that halts on every input), where `oneWayPuzzle` allows any
Boolean function. It implies `oneWayPuzzle` (`oneWayPuzzle_of_oneWayPuzzleQuantumAdvice`). The
circuit model, probabilities and negligibility are those of `oneWayPuzzle`.

## Sources

- Dakshita Khurana and Kabir Tomer, "Commitments from Quantum One-Wayness", STOC 2024, arXiv:2310.11526v4, Definition 3.2 (pp. 13–14) and Section 3.1 (p. 12).
