# The computation of a Datalog program is the least fixpoint of its rules

Let $\Pi$ be a [constant-free Datalog program](datalog-queries-on-arbitrary-structures.md) with the intensional symbols $P_1,\dots,P_n$ of arities $k_1,\dots,k_n$, and let $\mathcal A$ be a structure with universe $A$, finite, infinite or empty, that interprets the extensional symbols of $\Pi$. For a tuple $\bar X=(X_1,\dots,X_n)$ of relations $X_i\subseteq A^{k_i}$ let $T_i(\bar X)\subseteq A^{k_i}$ be the set of the tuples $\bar a$ for which some rule of $\Pi$ with the head symbol $P_i$ has an instantiation with $\bar a$ at the head, when each $P_j$ in the body is interpreted by $X_j$. Then:

1. the map $T=(T_1,\dots,T_n)$ is monotone for componentwise inclusion;
2. the tuple of the relations $P^{\Pi,\mathcal A}_{i,\infty}$ that the computation of $\Pi$ over $\mathcal A$ gives is the least $\bar X$ with $T(\bar X)\subseteq\bar X$, that is, the [least fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md) of $T$;
3. so these relations do not depend on the order of the rules.

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [The least fixed point is the least pre-fixed point](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp-le.md)

## Expansion

A good expansion shows separately that the union of the stages is closed under the rules, for which it uses that rule bodies are finite and that every rule is applied infinitely often, and that every relation tuple closed under the rules contains all stages.

## Related topics

- [Least model equals least fixpoint for Datalog](../../../ComputerScience/databases/datalog/least-model-equals-least-fixpoint-for-datalog.md), for programs that act on sets of facts

## Sources

- M. Grohe and G. Schwandtner, *The Complexity of Datalog on Linear Orders*, Logical Methods in Computer Science 5(1), Paper 4, 2009, <https://doi.org/10.2168/LMCS-5(1:4)2009>, Section 2.1, p. 3 (not read; unverified), for the statements that the order of the rules has no effect and that the computed relations are a fixed point.
- The form given here and its proof are derived here.
