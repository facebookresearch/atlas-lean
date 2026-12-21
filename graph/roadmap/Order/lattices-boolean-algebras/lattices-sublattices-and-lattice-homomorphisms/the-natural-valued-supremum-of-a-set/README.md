# The natural-valued supremum of a set

Let $S$ be a set of natural numbers. Its natural-valued supremum is the least natural number $b$ such that $a\le b$ for every $a\in S$, if such a number exists. If no natural number bounds $S$ above, the operation returns zero by convention. For the empty set the bound condition holds for every natural number, so its least upper bound is zero.

## Idea

The same output can have two meanings. For the empty set, zero is a genuine least upper bound; for an unbounded set it is a fallback and need not bound any of its positive members.

## Statements

- [The natural-valued supremum of a set (`Nat.instSupSet`)](the-natural-valued-supremum-of-a-set.md).
- [The natural supremum of an unbounded set (`Nat.sSup_of_not_bddAbove`)](the-natural-supremum-of-an-unbounded-set.md). This isolates the fallback branch when no upper bound exists.
