# Containment of Datalog queries as unsatisfiability of a sentence with non-monadic fixpoints

One Datalog query is contained in another exactly when a sentence built from formulas that define them has no model, on all structures and on finite structures alike.

**Lemma (ten Cate and Segoufin).** Let $q_1 = (\Pi_1, R_1)$ and $q_2 = (\Pi_2, R_2)$ be [constant-free Datalog queries](datalog-queries-on-arbitrary-structures.md) over a relational vocabulary $\sigma$, with $R_1$ and $R_2$ of arity $k$. Let $\bar x = (x_1, \dots, x_k)$ be a tuple of pairwise distinct variables, and let $\varphi_1(\bar x)$ and $\varphi_2(\bar x)$ be formulas over $\sigma$, with free variables among $x_1, \dots, x_k$, of the extension of [unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md) UNFP with non-monadic least fixpoint operators such that, for $j = 1, 2$, every $\sigma$-structure $\mathcal A$ with universe $A$ and every $\bar a \in A^k$, $\mathcal A \models \varphi_j(\bar a)$ if and only if $\bar a \in q_j(\mathcal A)$. Let $P_1, \dots, P_k$ be pairwise distinct unary relation symbols not in $\sigma$, and

$$
\theta = \exists \bar x \Bigl(\varphi_1(\bar x) \wedge \bigwedge_{i=1}^{k} P_i(x_i)\Bigr) \wedge \neg \exists \bar x \Bigl(\varphi_2(\bar x) \wedge \bigwedge_{i=1}^{k} P_i(x_i)\Bigr),
$$

where, for $k = 0$, the conjunctions are empty and $\theta$ is $\varphi_1 \wedge \neg\varphi_2$. Then $\theta$ is a sentence of the extension over $\sigma \cup \{P_1, \dots, P_k\}$, and:

1. $q_1(\mathcal A) \subseteq q_2(\mathcal A)$ for every $\sigma$-structure $\mathcal A$ if and only if $\theta$ has no model;
2. $q_1(\mathcal A) \subseteq q_2(\mathcal A)$ for every finite $\sigma$-structure $\mathcal A$ if and only if $\theta$ has no finite model.

## Remarks

In the proof of its Theorem 7.2 the source states this equivalence for the formulas $\phi_{\Pi_1}$ and $\phi_{\Pi_2}$ obtained by writing the two queries as formulas of LFP, in the form that containment between $\Pi_1$ and $\Pi_2$ holds exactly when the sentence $\exists \overline{x}(\phi_{\Pi_1}(\overline{x}) \wedge \bigwedge_i P_i(x_i)) \wedge \neg\exists \overline{x}(\phi_{\Pi_2}(\overline{x}) \wedge \bigwedge_i P_i(x_i))$ is unsatisfiable (p. 44); the theorem it proves concerns satisfiability over all structures and over finite ones (Theorem 7.2, p. 44). The source does not fix the formulas $\phi_{\Pi_i}$; the page states the equivalence for any formulas of the extension that define the two queries on all $\sigma$-structures. The page reads the source's Datalog queries as constant-free and takes their computation on arbitrary structures from the linked page, since the source defines neither.

The source's claims beyond the statement above. The source observes that the whole reduction uses negation only in its Boolean form, that is, applied to sentences (p. 44).

## Depends on

- [Constant-free Datalog queries on arbitrary structures](datalog-queries-on-arbitrary-structures.md)
- [Unary negation fragment and unary negation fixpoint logic](unary-negation-fragment-and-fixpoint-logic.md)

## Proof depends on

None.

## Sources

- B. ten Cate and L. Segoufin, "Unary negation", *Logical Methods in Computer Science* 9(3), paper 25, 2013, pp. 1–46, doi:[10.2168/LMCS-9(3:25)2013](https://doi.org/10.2168/LMCS-9(3:25)2013); read in [arXiv:1309.2069v2](https://arxiv.org/abs/1309.2069v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 7.3, Theorem 7.2 and its proof, p. 44.
