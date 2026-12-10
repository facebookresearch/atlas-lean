# Ordinary chordal SLE trace

The trace is measurable in the sample at each fixed time.
There is a real Brownian motion under $P$ such that almost surely the entire sample path is a
capacity-two trace driven by $t\mapsto\sqrt{\kappa}\,B_t$. The definition uses Lean's real
square root (zero for $\kappa\le 0$) and imposes no separate restriction on $\kappa$.
See OpenAI, `SLELowerPositivity.lean`, lines 44–48.
