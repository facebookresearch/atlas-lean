# Solving levels of Recursed

A level has only finitely many room layouts, but entering the same chest recursively can create arbitrarily many room instances. Demaine, Kopinsky and Lynch prove that deciding whether the player, Rico, can reach a level’s purple crystal is RE-complete, and hence undecidable.

## Game rules

A chest starts a fresh room; a jar resumes a saved visit. The distinction matters even if both lead Rico back to the same room layout. The following pages describe the mechanics used in the reduction, not every object in the game.

- [Room layouts in Recursed](room-layouts.md)
- [Movement and object handling in Recursed](player-actions.md)
- [Persistent state of green-glowing objects](green-glow.md)
- [Entering and leaving a chest in Recursed](chest-calls.md)
- [Saving and resuming a room with a jar](jar-continuations.md)
- [Crystal reachability in Recursed](crystal-reachability.md)

## Gates in the reduction

The One-Time-Traversal passage limits a crossing to one use. The construction pairs it with a Proof-of-Holding passage, which Rico must cross carrying an object and cannot use to leave that object accessible at the entrance. The Prove–Verify rooms store a reusable bit; the Global-Lock records the transition from pushing to checking and stays unlocked.

- [One-time traversal in Recursed](one-time-traversal.md)
- [The Prove–Verify rooms in Recursed](prove-verify-rooms.md)
- [Which objects can enter the memory chest](memory-chest-entry.md)
- [The Global-Lock room in Recursed](global-lock.md)

## From dominoes to the crystal

A player chooses a sequence of dominoes beginning with a prescribed one. Each top word goes onto one stack, represented by the history of chest calls; each bottom word goes onto a second stack, represented by nested jars. For example, the paper’s dominoes $(01,0)$ and $(0,10)$, chosen in that order, give the same word $010$ on top and bottom.

During checking, Rico returns through the chests and opens the jars from the outside in. A two-way handshake tests whether the next two symbols match. A mismatch stops the check; emptying both stacks together returns Rico to the starting room with the original block, which lets Rico reach the crystal. The authors report that the level simulating a Turing machine has size linear in the machine’s encoding and that a halting computation has a solution of length polynomial in its running time.

- [Two-stack comparison of the domino words](domino-stack-comparison.md)
- [The reduction from halting to crystal reachability](halting-to-crystal.md)
- [Simulating a finite input sequence in Recursed](finite-play-simulation.md)
- [Solvable Recursed levels are recursively enumerable](recognizable-crystal-reachability.md)
- [RE-completeness of Recursed crystal reachability](re-completeness.md)

## A variant with cauldrons

Cauldrons let Rico switch between up to four worlds, each with its own chest history. They are not used in the construction above. In §4, Conjecture 1, Demaine, Kopinsky and Lynch conjecture that levels with cauldrons but without jars still have undecidable solvability.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), pp. 50:1–50:15. See §2 for game rules; Theorem 3.1, Lemmas 3.2–3.3 and Figures 2–9 for the reduction; the abstract and §1 for simulation size and length; and §4 for the cauldron variant. [Published paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.50/LIPIcs.ISAAC.2020.50.pdf); [full version cited by the authors](https://arxiv.org/abs/2002.05131v2).
