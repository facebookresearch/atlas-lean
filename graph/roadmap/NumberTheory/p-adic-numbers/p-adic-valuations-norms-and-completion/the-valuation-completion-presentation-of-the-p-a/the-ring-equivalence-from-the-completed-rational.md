# The ring equivalence from the completed rational valuation

For a prime $p$, the completion of $\mathbb Q$ for the multiplicative valuation `Rat.padicValuation p` (on a nonzero rational $x$ it records the exponent $-v_p(x)$ in the multiplicative copy of $\mathbb Z$, where $v_p(x)$ is the power of $p$ in $x$) is isomorphic as a ring to $\mathbb Q_p$. The forward map continuously extends the rational embedding. It preserves sums, products, zero and one; its inverse takes an element of $\mathbb Q_p$ back to the corresponding point in the completion.

Source: Mathlib, [WithVal, line 103](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/WithVal.lean#L103 "Padic.withValRingEquiv").
