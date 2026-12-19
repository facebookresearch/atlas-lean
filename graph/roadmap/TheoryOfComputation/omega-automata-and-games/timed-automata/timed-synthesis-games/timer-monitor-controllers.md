# Controllers in Timer–Monitor games

In a timed game with Timer alphabet $T$ and Monitor alphabet $M$, a controller implements the chosen player's strategy by one of two kinds of deterministic machine.

- **Monitor** reads Timer's timed letters $(a_i,t_i)$ and emits $b_i\in M$ on its $i$th transition. It has finitely many locations and finitely many clocks, initially zero. For each location and input letter, the guards partition the clock valuations, so from its unique initial location every timed input prefix gives a unique last output. Clocks advance by elapsed time and the selected transition may reset a subset to zero. There is no prescribed bound on the number of clocks in the controller sought.
- **Timer** has an initial output $(a_1,\tau_1)\in T\times\mathbb Q_{\geq0}$. Thereafter a deterministic finite automaton reads each $b_i$ and outputs the next pair $(a_{i+1},\tau_{i+1})$. These outputs are **delays**, not absolute timestamps. Only finitely many different delays occur in any one controller.

Timed *Church synthesis* asks whether Agent has a controller such that every play consistent with its outputs is winning for Agent. The clock bound on the winning-condition automaton is not a clock bound on Monitor's controller.

## Depends on

- [Strategies in Timer–Monitor games](timer-monitor-strategies.md)
- [Deterministic timed automata](../deterministic-timed-automata.md) (with total guards and transition outputs here).

## Proof depends on

None.

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §2, pp. 64:4–5 (DTA, controllers for each player and timed Church synthesis).
