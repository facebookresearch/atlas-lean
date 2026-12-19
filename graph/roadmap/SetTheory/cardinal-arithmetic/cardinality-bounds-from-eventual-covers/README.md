# Cardinality bounds from eventual covers

Let \(X\) be a type, \(a\) a cardinal in its universe, and \(F\) a proper filter on a countable index type \(I\). For each \(i\in I\), let \(S_i\subseteq X\). Suppose that for every \(x\in X\), the set \(\{i\in I:x\in S_i\}\) belongs to \(F\). If every \(S_i\) has cardinality at most \(a\), then \(X\) has cardinality at most \(a\).

## Idea

For an infinite cardinal $a$, a countable cover alone suffices: its union has size at most $\aleph_0\cdot a=a$. For finite $a$, eventual membership makes the difference. Given finitely many points, intersect their sets of indices. This intersection belongs to the proper filter, hence contains an index whose set contains all those points. Thus there cannot be more than $a$ points. By contrast, the singletons cover the natural numbers without eventually containing any given point along the cofinite filter.

## Statements

- [A bound from a countable family of sets (`Cardinal.mk_le_of_countable_eventually_mem`)](a-bound-from-a-countable-family-of-sets.md).
