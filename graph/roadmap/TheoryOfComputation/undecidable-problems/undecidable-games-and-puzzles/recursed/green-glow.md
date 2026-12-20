# Persistent state of green-glowing objects

An object’s green glow makes its state persist across visits to its room, including visits that generate a fresh room instance. A glowing door, once opened, stays open. When a glowing movable object is moved within its starting room, later visits find it at its new position; movement between rooms is remembered as well.

## Depends on

- [Room layouts in Recursed](room-layouts.md)
- [Movement and object handling in Recursed](player-actions.md)

## Proof depends on

None.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §2.4, p. 50:5.
