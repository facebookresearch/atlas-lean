# Constant-free Datalog queries are definable by negation-free formulas with non-monadic fixpoints

Every constant-free Datalog query can be written as a formula of least fixpoint logic without negation, which lies in the extension of unary negation fixpoint logic with non-monadic fixpoints.

**Lemma (ten Cate and Segoufin).** Let $q = (\Pi, R)$ be a [constant-free Datalog query](datalog-queries-on-arbitrary-structures.md) over a relational vocabulary $\sigma$, with $R$ of arity $k$. Then there is a formula $\varphi_q(x_1, \dots, x_k)$ over $\sigma$ of the extension of [unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md) UNFP with non-monadic least fixpoint operators, containing no negation, such that for every $\sigma$-structure $\mathcal A$, finite or infinite, with universe $A$, and every $\bar a \in A^k$,

$$
\mathcal A \models \varphi_q(\bar a) \quad\text{if and only if}\quad \bar a \in q(\mathcal A).
$$

Moreover, $\varphi_q$ can be computed from $q$.

## Remarks

The source states, in the proof of its Theorem 7.2: "A containment between two Datalog queries $\Pi_1, \Pi_2$ holds precisely if $\exists \overline{x}(\phi_{\Pi_1}(\overline{x}) \wedge \bigwedge_i P_i(x_i)) \wedge \neg\exists \overline{x}(\phi_{\Pi_2}(\overline{x}) \wedge \bigwedge_i P_i(x_i))$ is unsatisfiable, where $\phi_{\Pi_i}$ is the Datalog query $\Pi_i$ written as a formula of LFP. Note that $\phi_{\Pi_i}$ does not contain negation, and therefore belongs to the extension of UNFP with non-monadic fixed point operators." (p. 44). It describes UNFP as "a syntactic fragment of least fixpoint logic (LFP), i.e., the extension of full first-order logic with the least fixpoint operator" (p. 4). The page reads the source's Datalog queries as constant-free and takes their computation on arbitrary structures from the linked page, since the source defines neither. The page adds that $\varphi_q$ can be computed from $q$; the source uses these formulas in a reduction: "We reduce this problem to the problem at hand." (p. 44).

The source's claims beyond the statement above. For unary intensional relations: "all monadic datalog queries (i.e., datalog queries in which all IDB relations are unary [20]) are definable in UNFP." (p. 5).

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Unary negation fragment and unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md)

## Proof depends on

None.

## Expansion

No page holds a proof, and the source gives none. A good expansion gives the translation from a constant-free Datalog query to a formula of the extension and links a page for each step it uses: that the intensional relations of the computation form the least fixpoint, on every structure, of the map that the rules define on tuples of relations, and that this simultaneous least fixpoint is expressed by nested least fixpoint operators whose bodies have no first-order variable outside the bound tuple, as the linked definition of the extension requires. Leads: [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md); the source's reference for the semantics of LFP, L. Libkin, *Elements of Finite Model Theory*, Springer, 2004 (its reference [33], p. 4), which was not read; and the claim of Grohe and Schwandtner, quoted on the linked page of the computation, that the unions of the stages form a fixed point.

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", *Logical Methods in Computer Science* 9(3), paper 25, 2013, pp. 1–46, doi:[10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9(3:25)2013); read in [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 2.1, pp. 4–5 (UNFP as a fragment of LFP, and monadic Datalog), and Section 7.3, the proof of Theorem 7.2, p. 44.
