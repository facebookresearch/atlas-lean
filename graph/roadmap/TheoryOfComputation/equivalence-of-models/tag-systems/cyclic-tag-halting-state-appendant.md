# The halting-state appendant in a cyclic simulation

The cyclic tag program used in Neary’s halting reduction simulates a Turing machine and has a distinguished appendant $\alpha_h$ encoding its halt state. On the encoded input, the program appends $\alpha_h$ if and only if the simulated machine halts. This is an event in the cyclic computation, not the condition that its dataword becomes empty.

## Expansion

Describe the encoding of the machine and its input in the Neary–Woods cyclic simulation. Identify the appendant encoding the halt state and the step that appends it. The two directions needed here are that a simulated halt causes this appendant to be appended and that it is not appended on a nonhalting computation.

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Halting of a single-tape machine](../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Sources

- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, p. 655, first paragraph of the proof of Lemma 9 (the role of $\alpha_h$).
- Turlough Neary and Damien Woods, “P-completeness of Cellular Automaton Rule 110,” ICALP 2006, LNCS 4051, pp. 132–143, §§2–3 (the simulation cited there as reference 15).
