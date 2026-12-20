# Conditional expectation as an operator on L¹

Let $𝓖$ be a sub-σ-algebra on which the measure $μ$ is σ-finite, and let $F$ be a real normed vector space for which $L^1(μ;F)$ is complete. Conditional expectation in $L^1$ is a continuous real-linear operator from that space to itself. Mathlib constructs it by extending its action on integrable simple functions; its input and output are classes modulo almost-everywhere equality.

## Idea

An operator on classes needs no preferred version at each point. Its continuity allows the rule on simple functions to determine the result for limits in the integral norm.

## Statements

- [Conditional expectation on integrable equivalence classes](conditional-expectation-on-integrable-equivalenc.md) (`MeasureTheory.condExpL1CLM`)
