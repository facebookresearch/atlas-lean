# Scaling a measure in a set-function extension

Let $T$ assign continuous real-linear maps between real normed spaces to sets. Let $μ$ be a measure and $c$ a finite nonnegative extended real number. Suppose $T$ is additive on disjoint measurable sets of finite mass for each of $μ$ and $cμ$, and for each measure its operator norm on such sets is bounded by a constant times their mass. For every function $f$ into the domain space, the two Mathlib extensions of $T$ applied to $f$, formed with $μ$ and with $cμ$, coincide.

## Idea

It is the same set function on both sides, not one multiplied by $c$. The measures supply bounds for extending its values on simple functions.

## Statements

- [The extension is unchanged under finite rescaling](the-extension-is-unchanged-under-finite-rescalin.md) — `MeasureTheory.setToFun_congr_smul_measure`.
