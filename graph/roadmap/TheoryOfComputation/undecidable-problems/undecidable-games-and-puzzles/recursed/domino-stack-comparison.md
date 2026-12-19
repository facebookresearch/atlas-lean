# Two-stack comparison of the domino words

Given a finite nonempty list of dominoes, each with a top and bottom word, the procedure starts with two empty stacks and the prescribed first domino. For each chosen domino it pushes the symbols of the top word in order onto one stack and the symbols of the bottom word in order onto the other stack. It may choose further dominoes, with repetitions, or stop adding them. It then pops paired symbols, rejecting on a mismatch. It accepts when both stacks are empty together, and rejects if just one is empty.

## Depends on

- [The modified Post correspondence problem](../../post-correspondence-problem/mpcp.md)

## Proof depends on

None.

## Sources

- [Demaine, Kopinsky and Lynch, “Recursed Is Not Recursive: A Jarring Result,” ISAAC 2020, LIPIcs 181, article 50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50), §3, p. 50:6, the prescribed first domino and steps 1–5.
