# Completion at an infinite place

Given a field $K$ and an infinite place $v$, its completion at $v$ is the completion of $K$ in the absolute value represented by $v$: the distance from $x$ to $y$ is $v(x-y)$.

## Idea

A real place gives a completion isomorphic as a ring to $\mathbb R$, whereas a complex place gives one isomorphic to $\mathbb C$. For example, the usual inclusion of the rationals into the reals gives the first case; the usual inclusion of the Gaussian rationals into the complex numbers gives the second.

## Statements

- [Completing the field for the place metric](completing-the-field-for-the-place-metric.md) — `NumberField.InfinitePlace.Completion`.

## In Mathlib

- [The ring isomorphism with the reals at a real place](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean#L332 "NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal").
- [The ring isomorphism with the complex numbers at a complex place](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean#L307 "NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex").
