# Left multiplication preserves sums

Let $R$ be a semiring whose multiplication need neither be associative nor have a unit, with a topology making its addition and multiplication continuous. If a family $(f_i)_{i\in I}$ in $R$ sums to $a$ along a filter $L$ on finite subsets of $I$, then for each $b\in R$ the family $(bf_i)$ sums to $ba$ along $L$.

## Idea

Left distributivity handles each finite partial sum. Fixing the left factor makes the remaining operation a continuous function of one variable.

## Statements

- [Multiplying a sum by a fixed left factor (`HasSum.mul_left`)](multiplying-a-sum-by-a-fixed-left-factor.md)
