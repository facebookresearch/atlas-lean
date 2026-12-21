# Currying a dependent finite-support function

Given types indexed by dependent pairs $(i,j)$, with a zero in each value type and decidable equality of outer indices, a finitely supported section on those pairs gives a finitely supported outer section of finitely supported inner sections. At $i$ and then $j$ its value is the original value at $(i,j)$.

## Idea

The outer support is bounded by the projection of the original finite support, and each inner support comes from one of its slices.

## Statements

- [Currying a dependent finite-support function (`DFinsupp.sigmaCurry`)](the-construction-in-detail.md).
