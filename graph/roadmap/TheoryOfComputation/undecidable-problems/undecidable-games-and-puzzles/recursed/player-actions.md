# Movement and object handling in Recursed

Rico can run horizontally, jump to a surface at most three tiles higher, and fall without injury. Rico can pick up an adjacent object, but can carry only one at a time. While carrying it Rico can jump at most two tiles higher, drop it, or throw it horizontally or vertically. A thrown object falls on hitting a solid tile or reaching the apex of an upward throw. Rico can jump up through a horizontal ledge but cannot pass down through it; thrown and dropped objects pass through ledges in either direction.

A block is portable and can serve as a surface to stand on. Bringing or throwing any key against a door removes both the key and the door. A ring can be carried; it lowers Rico’s jump just as other carried objects do.

## Depends on

- [Room layouts in Recursed](room-layouts.md)

## Proof depends on

None.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §§2.1–2.2, pp. 50:3–50:4.
