# First-order logic with least fixed points on finite structures

Let $\sigma$ be a finite relational signature. The formulas of *first-order logic with least fixed points*, FO(LFP), over $\sigma$ are built as the [first-order formulas](first-order-logic-on-finite-structures.md), with relation variables of each arity allowed in atomic formulas besides the symbols of $\sigma$, and with one more rule:

- if $\varphi$ is a formula, $R$ a relation variable of arity $k$ that occurs in $\varphi$ only *positively*, that is, every atomic formula with $R$ lies under an even number of negations, and $x_1, \dots, x_k$ are distinct variables, then $[\mathrm{lfp}_{R, x_1 \dots x_k}\, \varphi](t_1, \dots, t_k)$ is a formula for all variables $t_1, \dots, t_k$.

In it $R$ and $x_1, \dots, x_k$ are bound. Let $\mathfrak A$ be a finite $\sigma$-structure with universe $A$, and fix the values of all other free variables. The map

$$
F(S) = \{\bar a \in A^k : \mathfrak A \models \varphi \text{ with } R \text{ read as } S \text{ and } x_i \text{ as } a_i\}
$$

on the subsets of $A^k$ is monotone: $S \subseteq S'$ implies $F(S) \subseteq F(S')$. Its least fixed point is $\bigcup_{i \ge 0} F^i(\varnothing)$, and it is reached after at most $|A|^k$ steps. The formula $[\mathrm{lfp}_{R, \bar x}\, \varphi](\bar t)$ holds if the values of $t_1, \dots, t_k$ form a tuple in this least fixed point. A Boolean query is *definable in FO(LFP)* on a class of finite structures if some sentence of FO(LFP) defines it in the sense of the page on first-order logic.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

None.

## Expansion

First compare the definition with L. Libkin, *Elements of Finite Model Theory* (Springer, 2004) (not read; unverified). A good expansion gives a page to the monotonicity of $F$, by induction on $\varphi$, and one to the description of the least fixed point by the iterates of $F$.

## Related topics

- [Definability in FO + LFP](../immerman-vardi-theorem/og-lfpdefinable.md), the case of ordered graphs.

## Sources

- These standard notions are defined here.
