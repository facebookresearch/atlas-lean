# Constant-free Datalog queries are definable in UNFP with non-monadic fixpoints

Every constant-free Datalog query can be written as a formula of least fixpoint logic in the extension of unary negation fixpoint logic with non-monadic fixpoints. Negation is needed at most for a sentence that is true in all structures, the empty one included.

Let $q = (\Pi, R)$ be a [constant-free Datalog query](datalog-queries-on-arbitrary-structures.md) over a relational vocabulary $\sigma$, with $R$ of arity $k$. Let $\top$ be the sentence $\exists x\,(x = x) \vee \neg \exists x\,(x = x)$.

1. There is a formula $\varphi_q(x_1, \dots, x_k)$ over $\sigma$ of the extension of [unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md) UNFP with non-monadic least fixpoint operators such that for every $\sigma$-structure $\mathcal A$, finite, infinite or empty, with universe $A$, and every $\bar a \in A^k$,

    $$
    \mathcal A \models \varphi_q(\bar a) \quad\text{if and only if}\quad \bar a \in q(\mathcal A).
    $$

    Moreover, $\varphi_q$ can be computed from $q$, and negation occurs in $\varphi_q$ only in subformulas $\top$.
2. If no rule of $\Pi$ has both a head of arity $0$ and an empty body, then $\varphi_q$ can be chosen without negation. For every $\Pi$, replacing $\top$ by $\exists x\,(x = x)$ in $\varphi_q$ gives a formula without negation that has the property of item 1 for all nonempty structures.

## Remarks

The source's claims beyond the statement above. Every monadic Datalog query, that is, one whose IDB relations are all unary (the source's reference [20]), is definable in UNFP (p. 5). UNFP is syntactically contained in least fixpoint logic (LFP), which adds the least fixpoint operator to full first-order logic (p. 4). In the proof of its Theorem 7.2 the source uses formulas for Datalog queries and observes that they contain no negation (p. 44).

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Unary negation fragment and unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md)

## Proof depends on

- [The computation of a Datalog program is the least fixpoint of its rules](datalog-computation-is-the-least-fixpoint-of-the-rules.md)
- [Simultaneous least fixed points as nested least fixed points](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/simultaneous-least-fixed-points-as-nested-least-fixed-points.md)

## Expansion

A good expansion gives a page to the formula of a single rule and one to the elimination of the relation variables one after another, with the check that the body of each least fixpoint operator has no first-order variable outside the bound tuple.

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", *Logical Methods in Computer Science* 9(3), paper 25, 2013, pp. 1–46, doi:[10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9(3:25)2013); read in [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 2.1, pp. 4–5 (UNFP as a fragment of LFP, and monadic Datalog), and Section 7.3, the proof of Theorem 7.2, p. 44.
- The form given here, with the empty structure, and the proof are derived here.
