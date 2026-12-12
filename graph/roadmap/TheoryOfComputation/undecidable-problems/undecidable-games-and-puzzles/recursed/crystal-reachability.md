# Crystal reachability in Recursed

A given Recursed level is **solvable** if there is a finite sequence of legal player inputs that, from the level’s initial state, brings Rico to its purple crystal. The decision problem takes the level as input and asks whether it is solvable; no bound on the length of a successful play is supplied.

## Depends on

- [Room layouts in Recursed](room-layouts.md)
- [Movement and object handling in Recursed](player-actions.md)
- [Entering and leaving a chest in Recursed](chest-calls.md)
- [Persistent state of green-glowing objects](green-glow.md)
- [Saving and resuming a room with a jar](jar-continuations.md)

## Proof depends on

None.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §2.1, p. 50:3; Theorem 3.1 and its containment argument, p. 50:6.
