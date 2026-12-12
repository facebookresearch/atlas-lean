# Minimum leaf size for a nonconstant Boolean function

Fix an integer $d\ge 2$ and a Boolean function $f$ that takes both values $0$ and $1$. A depth-$d$ formula is a tree of depth at most $d$ whose internal nodes are unbounded fan-in AND or OR gates and whose leaves are input bits or their negations. A gate's output is not shared between subformulas. The size $|\varphi|$ counts input-leaf occurrences, so several occurrences of the same literal count separately.

Let $L_d(f)$ be the least size of a depth-$d$ formula computing $f$. Write $L_d^{\wedge}(f)$ or $L_d^{\vee}(f)$ for the same minimum restricted to formulas whose output gate is AND or OR, respectively. These three minima are defined here only for nonconstant functions.

## Depends on

- [Formula gates and their uses](../../../minimum-circuit-size-problem/is-formula.md)
- [Leaf size counts input occurrences](../../../minimum-circuit-size-problem/leaf-size.md)

## Proof depends on

None (definition).

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §2, p. 34:12, before and after Definition 2.1.
