# Properties of enriched abstractions

Let $\mathcal T$ be an [$\mathcal{ALCI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ a [signature](aboxes-under-the-standard-name-assumption.md) that contains every role name of $\mathcal T$, and suppose that $\mathcal T$ is [$\Sigma$-extensional](sigma-extensional-tboxes.md) and that it [admits trivial models](tboxes-admitting-trivial-models.md). Write $\mathcal T' \cup \mathcal T^{\exists}$ for the [enriched $\Sigma$-abstraction](enriched-abstractions.md) of $\mathcal T$. The following hold for every ABox $\mathcal A$ and every concept name $A$ other than the concept names $Z_B$ of the abstraction:

1. $\mathcal A|_\Sigma$ is consistent w.r.t. $\mathcal T$ if and only if $\mathcal A$ is consistent w.r.t. $\mathcal T' \cup \mathcal T^{\exists}$.
2. With $A'$ the $\Sigma$-abstraction of $A$, for every $a \in \mathsf{Ind}(\mathcal A)$, $\mathcal T, \mathcal A|_\Sigma \models A(a)$ if and only if $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models A'(a)$, and $\mathcal T, \mathcal A|_\Sigma \models \exists x\, A(x)$ if and only if $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models \exists x\, A'(x)$.
3. For PEQs, $\mathcal T^{\exists}$ is monadic [$\mathrm{Datalog}^{\neq}$-rewritable](datalog-rewritable-tboxes.md).
4. Provided $\mathcal A|_\Sigma$ is consistent w.r.t. $\mathcal T$, $\mathcal T' \cup \mathcal T^{\exists}, \mathcal A \models q(\vec a)$ holds if and only if $\mathcal T^{\exists}, \mathcal A \models q(\vec a)$ holds, for every [positive existential query](positive-existential-and-conjunctive-queries.md) $q(\vec x)$ and every tuple $\vec a$ of individual names in $\mathsf{Ind}(\mathcal A)$ of the length of $\vec x$.

Here, for a TBox $\mathcal S$, an ABox $\mathcal B$, a concept $E$ and an individual name $a$, $\mathcal S, \mathcal B \models E(a)$ means that $a \in E^{\mathcal I}$ for every model $\mathcal I$ of $\mathcal S$ and $\mathcal B$, and $\mathcal S, \mathcal B \models \exists x\, E(x)$ means that $E^{\mathcal I} \neq \varnothing$ for every such model; for a PEQ, $\models$ is the [certain answer](certain-answers-over-a-tbox-and-an-abox.md) relation.

## Remarks

The source's claims beyond the statement above. By Points (3) and (4), OMQs $(\mathcal T' \cup \mathcal T^{\exists}, q)$ with $q$ a PEQ are tractable to evaluate on the ABoxes whose $\Sigma$-part is consistent w.r.t. $\mathcal T$ (p. 34). For Point (3) the proof observes that $\mathcal T^{\exists}$ can be viewed as a DL-Lite$_{\mathcal R}$-TBox and that every OMQ whose TBox belongs to DL-Lite$_{\mathcal R}$ and whose query is a PEQ is known to have a rewriting into a union of CQs, citing its references [CDGL+07] and [ACKZ09] (p. 35). The source uses $\models E(a)$ and $\models \exists x\, E(x)$ for a concept $E$ without defining them; the page reads them as above.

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
- [Decoding concepts from a Σ-abstraction](decoding-concepts-from-a-sigma-abstraction.md)
- [A hom-initial model for the auxiliary TBox of an enriched abstraction](hom-initial-model-for-the-auxiliary-tbox.md)

## Expansion

For Point (3) the proof reads $\mathcal T^{\exists}$ as a TBox of the description logic DL-Lite$_{\mathcal R}$ and uses that every OMQ whose TBox is a DL-Lite$_{\mathcal R}$-TBox and whose query is a PEQ can be rewritten into a union of CQs, a result for which the source cites, on p. 35, articles of Calvanese, De Giacomo, Lembo, Lenzerini and Rosati in the *Journal of Automated Reasoning* 39(3) (2007) and of Artale, Calvanese, Kontchakov and Zakharyaschev in the *Journal of Artificial Intelligence Research* 36 (2009). For Point (4) it maps a model of $\mathcal T' \cup \mathcal T^{\exists}$ and $\mathcal A$ homomorphically into a hom-initial model of $\mathcal T^{\exists}$ and $\mathcal A$ and uses that PEQs are preserved under homomorphisms of interpretations (p. 35). [Unions of conjunctive queries are preserved under homomorphisms](../../../../../ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/cores-and-minimization/unions-of-conjunctive-queries-are-preserved-under-homomorphisms.md) states the preservation for databases, not for interpretations. A good expansion links pages for DL-Lite$_{\mathcal R}$-TBoxes and the rewritability of their OMQs with PEQs into unions of CQs, and for the preservation of PEQs under homomorphisms of interpretations.

[Decoding concepts from a Σ-abstraction](decoding-concepts-from-a-sigma-abstraction.md) gives the interpretation identity used to pass from a model of the enriched abstraction back to a model of the original TBox. The [hom-initial model for the auxiliary TBox](hom-initial-model-for-the-auxiliary-tbox.md) gives the comparison model used in Point (4). The remaining steps are the reverse model construction used in Points (1) and (2), the DL-Lite$_{\mathcal R}$ syntax and rewriting into unions of conjunctive queries used in Point (3), and the homomorphism into the comparison model and preservation of positive existential queries under that map in Point (4).

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 6, pp. 34–35 (Lemma 6.7 and its proof).
