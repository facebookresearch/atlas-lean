# Brownian scaling

Let $B=(B_t)_{t\ge 0}$ be a standard [real Brownian motion](../real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md) under a measure $P$ on a measurable space $\Omega$. For every real $c>0$, the process

$$
Y_t(\omega)=\frac{B_{ct}(\omega)}{\sqrt{c}},\qquad t\ge 0,\quad \omega\in\Omega,
$$

is also a standard real Brownian motion under $P$. In particular, the Brownian law here includes almost sure continuity of the paths as well as the finite-dimensional distributions.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `ProbabilityTheory.IsBrownianReal.smul` (`Mathlib/Probability/BrownianMotion/Basic.lean`, lines 311–316).
