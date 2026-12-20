# Totally real fields

A field $K$ is totally real if every infinite place of $K$ is real: each embedding of $K$ into $\mathbb C$ has image in $\mathbb R$. The condition is universal, so it imposes no restriction when there are no such embeddings.

## Idea

For example, the two embeddings of the field generated over the rationals by $\sqrt{2}$ send it to $\sqrt{2}$ and $-\sqrt{2}$. Both values are real. By contrast, the real cube root of $2$ also has two non-real conjugates, so its field is real in one embedding but not totally real.

## Statements

- [Reality at every embedding](reality-at-every-embedding.md) — `NumberField.IsTotallyReal`.

## In Mathlib

- [The opposite extreme: every infinite place is complex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean#L209 "NumberField.IsTotallyComplex")
