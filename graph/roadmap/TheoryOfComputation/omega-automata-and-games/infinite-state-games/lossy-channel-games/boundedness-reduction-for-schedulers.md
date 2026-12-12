# The boundedness reduction for probabilistic lossy channel schedulers

The starting problem in the reduction of Baier, Bertrand and Schnoebelen concerns a lossy FIFO channel system with one channel. From a designated control location with the channel empty, *bounded* means that only finitely many configurations (location and channel word) are reachable. Here losses are nondeterministic. In the constructed system, a scheduler chooses enabled rules, and the losses after each rule are probabilistic.

## Expansion

Break down the boundedness lower bound credited to Mayr and the construction in Figure 7 of Baier, Bertrand and Schnoebelen. The latter combines the original system with a channel-cleaning gadget and distinguished locations `success` and `fail`. Account for both directions of its test for unboundedness: the required scheduler must visit `success` infinitely often and `fail` only finitely often with probability one. The figure for this test is distinct from the preceding positive-probability construction with an absorbing sink.

## Depends on

- [Lossy channel systems](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)
- [Deterministic state-history scheduler](../../../../ComputerScience/heuristic-search-and-planning/markov-decision-processes/scheduler.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- C. Baier, N. Bertrand and P. Schnoebelen, [*Verifying nondeterministic probabilistic channel systems against ω-regular linear-time properties*](https://doi.org/10.1145/1297658.1297663), ACM Transactions on Computational Logic 9(1), article 5 (2007). [Authors' version](https://arxiv.org/abs/cs/0511023v3), §§5.3.1–5.3.2: definition of boundedness, Figures 6–7, and the proof of Lemma 5.12.
- R. Mayr, [*Undecidable problems in unreliable computations*](https://doi.org/10.1016/S0304-3975%2802%2900646-1), Theoretical Computer Science 297 (2003), 337–354; cited for boundedness by Baier, Bertrand and Schnoebelen in §5.3.1.
