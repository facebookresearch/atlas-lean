# The two binary simulators for a cyclic tag system

Neary uses two different binary tag systems. In the first, a cyclic program $C$ with $p$ appendants determines a word $u$ over $\{b,c\}$. The rules are $b\to b$ and $c\to u$, and the deletion number is $\beta=4p$. The bits $0$ and $1$ are encoded by $bbubb$ and $bbbub$, respectively. If appendant $m$ is marked, the first encoded bit is entered with shift $(\beta-4m)\bmod\beta$. This simulator models steps of $C$; it does not use a short dataword to signal a Turing halt.

The second construction uses deletion number $10p$ and different tracks in the rule word. Its initial dataword is a suffix of that rule word. The construction distinguishes the step that **appends** the designated halt-state appendant, not every visit of the cyclic marker to that appendant.

## Expansion

- For the first simulator, give the tracks from Table 1, the input encoding from Definition 7, and the configuration encoding in (1). Account for the garbage blocks when passing from (3) to (4) in Lemma 8: the shift at the next encoded bit records the next marked appendant. The garbage grows exponentially during the simulation.
- For the modified simulator, give the input and halting tracks of Table 2. Trace how the input track produces the encoded cyclic input, and how appending the halt-state appendant eventually leaves only $b$ symbols. The rule $b\to b$ then repeats until the dataword is shorter than the deletion number.

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)
- [The binary tag-system halting problem](binary-tag-halting-problem.md)

## Proof depends on

- [Shift change across a tag-system word](tag-system-shift-change.md)
- [The halting-state appendant in a cyclic simulation](cyclic-tag-halting-state-appendant.md)

## Sources

- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, p. 650 (garbage growth), §§3.1–3.2, pp. 652–655 (Table 1, Definition 7, and Lemma 8), and pp. 655–656 (the construction in the proof of Lemma 9 and Table 2).
