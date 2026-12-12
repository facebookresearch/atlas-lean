# Encoding a Turing tape and control state with Magic tokens

At the start of a computational step in Churchill, Biderman and Herrick's two-player Magic position, a creature token represents each initialized tape cell of Rogozhin's two-state, eighteen-symbol machine. A token's *power* and *toughness* are the two numbers in its size. Both equal $d+2$ for a cell at distance $d$ from the read head. The scanned cell is the unique $2/2$ tape token. Of the tape tokens, Alice controls only the most recently written one, on the cell the head just left; Bob controls all the others, including the token about to be read. Cells strictly to its left are green and cells strictly to its right are white; the scanned cell's color does not determine its symbol.

The symbol is the creature type. In order from symbol 1 to symbol 18, the types are Aetherborn, Basilisk, Cephalid, Demon, Elf, Faerie, Giant, Harpy, Illusion, Juggernaut, Kavu, Leviathan, Myr, Noggle, Orc, Pegasus, Rhino and Sliver. For example, a green $5/5$ Aetherborn represents symbol 1 three cells to the left, and a white $10/10$ Sliver represents symbol 18 eight cells to the right. A green Lhurgoyf and a white Rat mark the two ends of the initialized segment. Beyond either end the tape is blank (symbol 3, Cephalid).

The controller consists of two sets of creatures, one per machine state. At the instant the cell is read, one set is *phased in* and the other is *phased out*: the latter's abilities do not trigger. The active set encodes the current state. Within it, a creature's card text specifies which dying creature type it responds to and which token it creates. Table 2 of the source gives the entries of both sets.

## Depends on

- [Single-tape machines and their state-symbol classes](../../turing-machines/universal-machines/small-universal-turing-and-register-machines/state-symbol-complexity-of-universal-turing-machines.md)

## Proof depends on

None.

## Sources

- A. Churchill, S. Biderman and A. Herrick, [“Magic: The Gathering Is Turing Complete”](https://doi.org/10.4230/LIPIcs.FUN.2021.9), *FUN 2021*, LIPIcs 157 (2020), article 9, §§3.1–3.4, 4.5, Appendix A.6 and Appendix B, Table 2.
