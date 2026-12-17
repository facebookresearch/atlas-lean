# Earlier halting is preserved and all three positions depend only on length and time

Supply a horizon function $H$ of the input length. If the source returns bit $b$ by a time
$t\le H(|x|)$, simulation on $x$ writes $b$ at the fixed final action. For every other input
of the same length the three head positions agree after every physical tick, with no hypothesis
that the other run has the same verdict or even halts by the horizon. No cost for constructing
the supplied schedule from $H$ is included.

## Sources

- Arora–Barak, joint 8 January 2007 draft, §1.2, Remark 1.10 following Claim 1.9, pp. 20–21, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the all-head obliviousness assertion in the fixed-horizon decision model specified here.
