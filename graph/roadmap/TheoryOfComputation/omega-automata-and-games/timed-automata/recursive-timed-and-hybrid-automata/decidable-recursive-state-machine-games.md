# Reachability games on recursive state machines are decidable

A recursive state machine consists of finitely many finite components. Each box calls a component: a call pushes the box onto the stack and enters the callee at the indicated entry. At an exit, the machine pops the pending box and goes to its return port for that exit; an exit with empty stack terminates the run. At an ordinary move, the player who owns the current location chooses an enabled action. There are no real-valued variables or delays.

Given such a machine, a partition of its locations between two players, an initial node $v$ and a set $F$ of final locations, one can decide whether the first player has a strategy such that, against every strategy of the second player, play from $v$ with empty stack visits a location in $F$. The stack can have any depth at that visit. The players' strategies may depend on the entire finite play, not just the current component activation.

## Proof sketch

Etessami's algorithm solves data-flow equations for the recursive game graph. It keeps minimal sets of exits that a player can force, rather than enumerating configurations of the unbounded stack.

## Depends on

- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. N. Krishna, L. Manasa and A. Trivedi, [“Improved Undecidability Results for Reachability Games on Recursive Timed Automata”](https://doi.org/10.4204/EPTCS.161.21), *GandALF 2014*, EPTCS 161, §2.1, p. 247 (strategies), and §2.2, pp. 248–249 (recursive state machines and the decidability of their reachability games). The result concerns two-player games, not the one-player reachability problem discussed in the preceding paragraph.
- K. Etessami, [“Analysis of Recursive Game Graphs Using Data Flow Equations”](https://doi.org/10.1007/978-3-540-24622-0_23), *VMCAI 2004*, pp. 282–296, abstract (reachability winning strategies and summaries by sets of exits).
