# Markov kernel

Let $X$ and $Y$ be measurable spaces. A kernel $K$ from $X$ to $Y$ assigns a
measure $K(x,\cdot)$ on $Y$ to each $x\in X$, with $x\mapsto K(x,B)$
measurable for every measurable $B\subseteq Y$.

The kernel is **Markov** if $K(x,\cdot)$ is a probability measure for every
$x\in X$, that is, $K(x,Y)=1$ for every $x$.

## Sources

- Mathlib, [`ProbabilityTheory.IsMarkovKernel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Defs.lean#L136-L138), with [`ProbabilityTheory.Kernel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Defs.lean#L50-L63) and [`MeasureTheory.Measure.measurable_measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/GiryMonad.lean#L77-L79).
