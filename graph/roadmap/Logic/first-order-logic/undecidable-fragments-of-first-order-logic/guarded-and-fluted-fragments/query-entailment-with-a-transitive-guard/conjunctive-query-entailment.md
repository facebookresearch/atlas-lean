# Conjunctive query entailment

A Boolean conjunctive query over a relational signature is an existentially quantified finite conjunction of atomic formulas; a sentence of a logic entails (respectively finitely entails) a query when every admissible model (respectively every finite admissible model) of the sentence satisfies the query.

Fix a countably infinite, equality- and constant-free relational signature $\Sigma$. A *(Boolean) conjunctive query* (CQ) over $\Sigma$ is a first-order sentence of the form

$$
q = \exists x_1 \dots \exists x_k\,\bigwedge_{j=1}^m A_j(\bar y_j),
$$

where $k, m \in \mathbb N$, each $A_j \in \Sigma$ has positive arity $r_j$, and each $\bar y_j$ is an $r_j$-tuple of variables chosen from $\{x_1, \dots, x_k\}$. In the degenerate case $m = 0$, the empty conjunction is $\top$ (satisfied by every structure with a nonempty domain); when $k = 0$, there are no existential quantifiers and necessarily $m = 0$ since all relation symbols have positive arity.

A $\Sigma$-structure $\mathfrak A$ (with nonempty domain $A$) *satisfies* $q$ (written $\mathfrak A \models q$) if there exists a map $v : \{x_1, \dots, x_k\} \to A$ such that $(v(\bar y_j)) \in A_j^{\mathfrak A}$ for every $j \in \{1, \dots, m\}$ (when the body is nonempty, $m \ge 1$, and every variable in $\{x_1, \dots, x_k\}$ occurs in at least one body atom, this agrees with the empty tuple being an answer to $q$ without constants in [answers of a conjunctive query](../../../../../ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md), whose admissibility condition requires a nonempty body).

Let $\mathcal L$ be a logic over $\Sigma$ equipped with a class $\mathcal M_{\mathcal L}$ of admissible $\Sigma$-structures (for instance, all $\Sigma$-structures with nonempty domains, or those interpreting a designated binary guard predicate transitively). Given an $\mathcal L$-sentence $\varphi$ and a Boolean CQ $q$:

- $\varphi$ *entails* $q$ (written $\varphi \models q$) if every $\mathfrak A \in \mathcal M_{\mathcal L}$ with $\mathfrak A \models \varphi$ also satisfies $\mathfrak A \models q$;
- $\varphi$ *finitely entails* $q$ (written $\varphi \models_{\mathrm{fin}} q$) if every finite $\mathfrak A \in \mathcal M_{\mathcal L}$ with $\mathfrak A \models \varphi$ also satisfies $\mathfrak A \models q$.

Index the variables and the relation symbols of each positive arity in $\Sigma$ by $\mathbb N$, and fix a canonical primitive-recursive injective encoding $\langle \cdot \rangle$ of pairs $(\varphi, q)$ (as finite syntax trees built from constructor tags, natural-number indices and finite lists via standard primitive-recursive pairing and list encodings) into $\mathbb N$ whose partial decoding is primitive recursive (making the type of pairs $(\varphi, q)$ primcodable). The *general CQ entailment problem* for $\mathcal L$ is the predicate on pairs $(\varphi, q)$ (coded via $\langle \cdot \rangle$) holding when $\varphi \models q$, and the *finite CQ entailment problem* is the predicate holding when $\varphi \models_{\mathrm{fin}} q$. For a fixed Boolean CQ $q_0$, the *general* (respectively *finite*) *entailment problem for $q_0$* over $\mathcal L$ is the restriction of the predicate to pairs $(\varphi, q_0)$ with $\varphi$ varying over $\mathcal L$-sentences (using the corresponding primcodable encoding $\langle \varphi \rangle$).

## Remarks

Bednarczyk and Kieroński, KR 2025 (Section 2, pp. 90–91) define conjunctive queries and the (finite) entailment problem for a logic $\mathcal L$ and a class of queries $\mathcal Q$, without specifying a concrete coding of pairs $(\varphi, q)$ or the degenerate cases $m = 0$ and $k = 0$; the page adds the primitive-recursive encoding (meeting the primcodable contract of multi-stack decidability and many-one reductions), the degenerate cases, and the fixed-query specialization used in Section 5 (pp. 96–97). By definition, $\varphi$ fails to (finitely) entail $q$ exactly when $\varphi \land \neg q$ has a (finite) model in $\mathcal M_{\mathcal L}$.

## Depends on

- [Answers of a conjunctive query](../../../../../ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 2, pp. 90–91; Section 5, pp. 96–97.
