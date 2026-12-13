# Properties of enriched abstractions

Let $\mathcal T$ be an [$\mathcal{ALCI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ a [signature](aboxes-under-the-standard-name-assumption.md) that contains every role name of $\mathcal T$, and assume that $\mathcal T$ is [$\Sigma$-extensional](sigma-extensional-tboxes.md) and [admits trivial models](tboxes-admitting-trivial-models.md). Let $\mathcal T' \cup \mathcal T^{\exists}$ be the [enriched $\Sigma$-abstraction](enriched-abstractions.md) of $\mathcal T$. Then, for every ABox $\mathcal A$ and every concept name $A$ that is none of the concept names $Z_B$ of the abstraction:

1. $\mathcal A|_\Sigma$ is consistent w.r.t. $\mathcal T$ if and only if $\mathcal A$ is consistent w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$.
2. With $A'$ the $\Sigma$-abstraction of $A$, for every $a \in \mathsf{Ind}(\mathcal A)$, $\mathcal T, \mathcal A|_\Sigma \models A(a)$ if and only if $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models A'(a)$, and $\mathcal T, \mathcal A|_\Sigma \models \exists x\, A(x)$ if and only if $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models \exists x\, A'(x)$.
3. $\mathcal T^{\exists}$ is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md) for PEQs.
4. If $\mathcal A|_\Sigma$ is consistent w.r.t. $\mathcal T$, then $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models q(\vec a)$ if and only if $\mathcal T^{\exists}, \mathcal A \models q(\vec a)$, for every [positive existential query](positive-existential-and-conjunctive-queries.md) $q(\vec x)$ and every tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$.

Here, for a TBox $\mathcal S$, an ABox $\mathcal B$, a concept $E$ and an individual name $a$, $\mathcal S, \mathcal B \models E(a)$ means that $a \in E^{\mathcal I}$ for every model $\mathcal I$ of $\mathcal S$ and $\mathcal B$, and $\mathcal S, \mathcal B \models \exists x\, E(x)$ means that $E^{\mathcal I} \neq \varnothing$ for every such model; for a PEQ, $\models$ is the [certain answer](certain-answers-over-a-tbox-and-an-abox.md) relation.

## Remarks

The source states: "Lemma 6.7. Let $\mathcal T$ be an $\mathcal{ALCI}$-TBox, $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ contain all role names in $\mathcal T$, and assume that $\mathcal T$ is $\Sigma$-entensional and admits trivial models. Let $\mathcal T' \cup \mathcal T^{\exists}$ be the enriched $\Sigma$-abstraction of $\mathcal T$. Then for every ABox $\mathcal A$ and all concept names $A$ (that are not among the fresh symbols in $\mathcal T'$): (1) $\mathcal A|_\Sigma$ is consistent w.r.t. $\mathcal T$ iff $\mathcal A$ is consistent w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$; (2) for all $a \in \mathsf{Ind}(\mathcal A)$ and the $\Sigma$-abstraction $A'$ of $A$: $\mathcal T, \mathcal A|_\Sigma \models A(a)$ iff $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models A'(a)$ and $\mathcal T, \mathcal A|_\Sigma \models \exists x\, A(x)$ iff $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models \exists x\, A'(x)$; (3) $\mathcal T^{\exists}$ is monadic $\mathrm{Datalog}^{\neq}$-rewritable for PEQs; (4) if $\mathcal A|_\Sigma$ is consistent w.r.t. $\mathcal T$, then $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models q(\vec a)$ iff $\mathcal T^{\exists}, \mathcal A \models q(\vec a)$ for all PEQs $q$ and all $\vec a$." (p. 34). Of Point (3) its proof says: "(3) is a consequence of the fact that $\mathcal T^{\exists}$ can be viewed as a TBox formulated in the description logic DL-Lite$_{\mathcal R}$ and that any OMQ $(\mathcal T, q)$ with $\mathcal T$ a DL-Lite$_{\mathcal R}$-TBox and $q$ a PEQ is known to be rewritable into a union of CQs [CDGL+07, ACKZ09]." (p. 35). The source uses $\models E(a)$ and $\models \exists x\, E(x)$ for a concept $E$ without defining them; the page reads them as above.

The source's claims beyond the statement above. "Points (3) and (4) together state that evaluating OMQs $(\mathcal T' \cup \mathcal T^{\exists}, q)$ with $q$ a PEQ is tractable on ABoxes whose $\Sigma$-part is consistent w.r.t. $\mathcal T$." (p. 34).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md)
- [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [TBoxes rewritable into Datalog with inequalities](datalog-rewritable-tboxes.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)

## Proof depends on

- [Datalog programs with inequalities over ABoxes](datalog-programs-with-inequalities.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 6, pp. 34–35 (Lemma 6.7 and its proof).
