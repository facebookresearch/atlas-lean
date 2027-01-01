# The union of the cyclic Datalog stages is closed under every rule

Even when a computation on an infinite structure does not stop growing at a finite stage, no rule adds a tuple to the union of the stages.

**Lemma.** Let $\Pi$ be a [constant-free Datalog program](datalog-queries-on-arbitrary-structures.md) and $\mathcal A$ a finite or infinite relational structure interpreting all its extensional symbols and none of its intensional symbols. Fix any order in which to cycle through the rules. For each intensional symbol $R$, let $R_i$ be its relation after $i$ steps, starting with $R_0=\varnothing$, and set

$$
R_\infty=\bigcup_{i\ge 0}R_i.
$$

Interpret the extensional symbols as in $\mathcal A$ and each intensional symbol $R$ by $R_\infty$. For every rule of $\Pi$ and every assignment of its variables to elements of the universe, if all its body atoms hold in this interpretation, its head atom holds there as well. For an empty program there are no rules to check.

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)

## Proof depends on

None.

## Sources

- M. Grohe and G. Schwandtner, [*The Complexity of Datalog on Linear Orders*](https://arxiv.org/abs/0902.1179v2), Logical Methods in Computer Science 5(1:4), 2009, §2.1, pp. 2–3, especially the fixed-point observation after the cyclic computation on p. 3.
