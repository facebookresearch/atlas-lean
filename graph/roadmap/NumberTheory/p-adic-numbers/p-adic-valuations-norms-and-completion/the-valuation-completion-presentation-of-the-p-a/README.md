# The valuation-completion presentation of the p-adic field

For a prime $p$, the completion of $\mathbb Q$ for the multiplicative valuation `Rat.padicValuation p` (on a nonzero rational $x$ it records the exponent $-v_p(x)$ in the multiplicative copy of $\mathbb Z$, where $v_p(x)$ is the power of $p$ in $x$) is isomorphic as a ring to $\mathbb Q_p$. The forward map continuously extends the rational embedding. It preserves sums, products, zero and one; its inverse takes an element of $\mathbb Q_p$ back to the corresponding point in the completion.

## Idea

A rational Cauchy sequence specifies an element on either side. The comparison changes how the limit is represented, not the arithmetic done on approximating sequences.

## Statements

- [The ring equivalence from the completed rational valuation](the-ring-equivalence-from-the-completed-rational.md) — `Padic.withValRingEquiv`.

## In Mathlib

- [`Rat.HeightOneSpectrum.adicCompletion.padicEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean#L144 "Rat.HeightOneSpectrum.adicCompletion.padicEquiv") — the continuous algebra equivalence for a height-one prime over the rational integers.
