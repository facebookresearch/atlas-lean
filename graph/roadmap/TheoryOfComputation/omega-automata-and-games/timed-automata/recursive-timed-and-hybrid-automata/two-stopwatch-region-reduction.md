# Region reduction for two glitch-free stopwatches

The region construction for an untimed reachability objective has to preserve moves even after a return. For two configurations to correspond, the current locations must agree, the current valuations must belong to the same region, and corresponding stack frames must contain the same box and the same saved region. A matching move must perform the same discrete action, but its delay may differ.

To complete the reduction, specify the finite partition of nonnegative valuations for the two stopwatches, check guards, resets and the four possible pairs of rates, and build the recursive state machine on locations and boxes decorated with regions. Show how its moves preserve ownership and visits to the target in both directions, and apply the reachability-game decision procedure for a recursive state machine. The call stack itself is not truncated.

## Depends on

- [Recursive hybrid automata and their reachability games](recursive-hybrid-automata-and-their-reachability.md)

## Proof depends on

None.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §§2.2 and 3.3, explanation preceding Theorem 2.
- The same authors, [“On The Reachability Problem for Recursive Hybrid Automata with One and Two Players”](https://arxiv.org/abs/1406.7289v2), version 2, §§7.1–7.2, Lemmas 14–17 and the construction of the region abstraction.
