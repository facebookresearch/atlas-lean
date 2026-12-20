# Region reduction for two glitch-free stopwatches

The proof obligation is to construct a finite recursive state machine that preserves the winner of the untimed reachability game, without bounding the call stack. In the proposed relation, corresponding configurations have the same location, their two stopwatch valuations lie in the same region, and corresponding stack frames contain the same box and the same saved region. A matching move must perform the same discrete action, but its delay may differ.

## Construction to verify

- For each of the four pairs of rates, establish which regions are reachable by a delay **throughout which the location invariant holds**. Verify enabled guards at the end of the delay, the resets, and the destination invariant.
- Verify the region transition from an ordinary node to a call port, including moves whose delay or resets change the region. Distinguish the source region, the region at the guard, and the valuation region at the call. Check that the box and the callee entry record the call valuation, and that a return restores all saved variables or retains all current variables as the box specifies.
- Prove that the concrete and abstract moves match in both directions, with the same owner and target membership. Only after this correspondence is established can the decision procedure for recursive games be applied.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)

## Proof depends on

- [Reachability games on recursive state machines are decidable](decidable-recursive-state-machine-games.md)

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §2.2, p. 249 (recursive games); §3.2, Definition 2 (invariants and timed moves); §3.3, Theorem 2.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §7.1, Lemmas 14–15 (regions), and §7.2, Lemmas 16–17 and the transition clauses of the region abstraction, pp. 48–49.
