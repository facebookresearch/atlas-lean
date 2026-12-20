# The two binary simulators for a cyclic tag system

Let $C$ be a cyclic tag program with $p$ appendants, the longest of length $r$. For the first binary simulator, choose an integer $s\ge 5\max(p,r)$ as in §3.1 and construct the word $u\in\{b,c\}^*$ of length $4ps$ from Table 1. The rules are $b\to b$ and $c\to u$, and the deletion number is $\beta=4p$. The bits $0$ and $1$ are encoded by $bbubb$ and $bbbub$, respectively. If appendant $m$ is marked, the first encoded bit is entered with shift $(\beta-4m)\bmod\beta$. This simulator models steps of $C$; it does not use a short dataword to signal a Turing halt.

For the cyclic program $C$ used to simulate a Turing machine, let $w$ be its cyclic input and $\alpha_h$ its designated halt-state appendant. The modified binary simulator of Lemma 9 has deletion number $\beta=10p$. On its prescribed input (the suffix of its $c$-rule word after the first $\beta-1$ symbols), it halts **if and only if** $C$ appends $\alpha_h$ on input $w$. A visit of the cyclic marker to $\alpha_h$ is not itself an append.

## Expansion

- For the first simulator, give the tracks from Table 1, the input encoding from Definition 7, and the configuration encoding in (1). Account for the garbage blocks when passing from (3) to (4) in Lemma 8: the shift at the next encoded bit records the next marked appendant. The garbage grows exponentially during the simulation.
- For the modified simulator, trace how the input track of Table 2 produces the encoded cyclic input. Account for both directions: if $C$ appends $\alpha_h$, the halting tracks eventually leave only $b$ symbols, and $b\to b$ repeats until the dataword is shorter than $\beta$; if $C$ never appends $\alpha_h$, show that the simulation continues without reaching a short dataword.

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)
- [The binary tag-system halting problem](binary-tag-halting-problem.md)

## Proof depends on

- [Shift change across a tag-system word](tag-system-shift-change.md)
- [The halting-state appendant in a cyclic simulation](cyclic-tag-halting-state-appendant.md)

## Sources

- Turlough Neary, [“Undecidability in Binary Tag Systems and the Post Correspondence Problem for Five Pairs of Words”](https://doi.org/10.4230/LIPIcs.STACS.2015.649), STACS 2015, p. 650 (garbage growth), §§3.1–3.2, pp. 652–655 (Table 1, Definition 7, and Lemma 8), and pp. 655–656 (the construction in the proof of Lemma 9 and Table 2).
