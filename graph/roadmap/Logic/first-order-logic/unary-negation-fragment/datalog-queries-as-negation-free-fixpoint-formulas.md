# Constant-free Datalog queries are definable by negation-free formulas with non-monadic fixpoints

Every constant-free Datalog query can be written as a formula of least fixpoint logic without negation, which lies in the extension of unary negation fixpoint logic with non-monadic fixpoints.

**Lemma (ten Cate and Segoufin).** Let $q = (\Pi, R)$ be a [constant-free Datalog query](datalog-queries-on-arbitrary-structures.md) over a relational vocabulary $\sigma$, with $R$ of arity $k$. Then there is a formula $\varphi_q(x_1, \dots, x_k)$ over $\sigma$ of the extension of [unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md) UNFP with non-monadic least fixpoint operators, containing no negation, such that for every $\sigma$-structure $\mathcal A$, finite or infinite, with universe $A$, and every $\bar a \in A^k$,

$$
\mathcal A \models \varphi_q(\bar a) \quad\text{if and only if}\quad \bar a \in q(\mathcal A).
$$

Moreover, $\varphi_q$ can be computed from $q$.

## Remarks

In the proof of its Theorem 7.2 the source writes each Datalog query $\Pi_i$ as a formula $\phi_{\Pi_i}$ of LFP, for use in the sentence whose unsatisfiability expresses containment, and observes that $\phi_{\Pi_i}$ contains no negation and hence lies in UNFP extended by non-monadic fixed point operators (p. 44). It notes that UNFP is syntactically contained in least fixpoint logic (LFP), which adds the least fixpoint operator to full first-order logic (p. 4). The page reads the source's Datalog queries as constant-free and takes their computation on arbitrary structures from the linked page, since the source defines neither. The page adds that $\varphi_q$ can be computed from $q$; the source uses these formulas in a reduction from the containment problem to the problem of Theorem 7.2 (p. 44).

The source's claims beyond the statement above. Every monadic Datalog query, that is, one whose IDB relations are all unary (the source's reference [20]), is definable in UNFP (p. 5).

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Unary negation fragment and unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md)

## Proof depends on

None.

## Expansion

The source gives no proof. A good expansion gives the translation from a constant-free Datalog query to a formula of the extension and links a page for each step it uses: that the intensional relations of the computation form the least fixpoint, on every structure, of the map that the rules define on tuples of relations, and that this simultaneous least fixpoint is expressed by nested least fixpoint operators whose bodies have no first-order variable outside the bound tuple, as the linked definition of the extension requires. Leads: [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md); the source's reference for the semantics of LFP, L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (its reference [33], p. 4); and the claim of Grohe and Schwandtner, credited on the linked page of the computation, that the unions of the stages form a fixed point.

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", *Logical Methods in Computer Science* 9(3), paper 25, 2013, pp. 1–46, doi:[10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9(3:25)2013); read in [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 2.1, pp. 4–5 (UNFP as a fragment of LFP, and monadic Datalog), and Section 7.3, the proof of Theorem 7.2, p. 44.
