# Entering and leaving a chest in Recursed

A chest names a fixed room; several chests may name the same room. Jumping into a chest suspends the parent room and starts a fresh instance of the named room at its specified entry point, with a pink exit flame there. Green-glowing objects retain their persistent state. A room may itself contain a chest naming that very room.

Leaving by the pink flame returns Rico through the chest to the suspended parent. The child’s ordinary local state is not saved for the next entry. Rico can carry at most one object across the boundary in either direction.

## Depends on

- [Room layouts in Recursed](room-layouts.md)
- [Movement and object handling in Recursed](player-actions.md)
- [Persistent state of green-glowing objects](green-glow.md)

## Proof depends on

None.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §§2.3–2.4, pp. 50:4–50:5.
