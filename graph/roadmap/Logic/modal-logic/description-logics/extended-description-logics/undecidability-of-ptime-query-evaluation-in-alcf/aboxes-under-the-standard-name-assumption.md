# ABoxes and their models under the standard name assumption

An *ABox* $\mathcal A$ is a nonempty finite set of *assertions* $A(a)$ and $r(a, b)$ with $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $a, b \in \mathsf{N_I}$: an [ABox](../../../alc-description-logic/abox.md) whose concept assertions are of concept names. $\mathsf{Ind}(\mathcal A)$ is the set of individual names that occur in $\mathcal A$. Individual names are interpreted as themselves (the *standard name assumption*): an [interpretation](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal I$ is a *model* of $\mathcal A$ if $\mathsf{Ind}(\mathcal A) \subseteq \Delta^{\mathcal I}$, $a \in A^{\mathcal I}$ for every $A(a) \in \mathcal A$, and $(a, b) \in r^{\mathcal I}$ for every $r(a, b) \in \mathcal A$. For an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) $\mathcal T$, a *model of $\mathcal T$ and $\mathcal A$* is an interpretation that is a model of both, and $\mathcal A$ is *consistent* w.r.t. $\mathcal T$ if $\mathcal T$ and $\mathcal A$ have a model.

A *signature* $\Sigma$ is a finite set of concept and role names, as for the [signatures](../../query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md) of description logic knowledge bases, and $\mathsf{sig}(\mathcal T)$ is the set of concept and role names that occur in a TBox $\mathcal T$. An ABox $\mathcal A$ is a $\Sigma$-*ABox* if every concept and role name that occurs in $\mathcal A$ is in $\Sigma$, and $\mathcal A|_\Sigma$ is the set of assertions of $\mathcal A$ that use a symbol of $\Sigma$.

## Remarks

The source states: "An ABox $\mathcal A$ is a non-empty finite set of assertions of the form $A(a)$ and $r(a, b)$ with $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$, and $a, b \in \mathsf{N_I}$." and "We use $\mathsf{Ind}(\mathcal A)$ to denote the set of individual names used in the ABox $\mathcal A$" (p. 6). On interpretations it states: "Note that we make the standard name assumption, that is, individual names are not interpreted as domain elements (like first-order constants), but as themselves." (p. 6), and "$\mathcal I$ is a model of an ABox $\mathcal A$ if all individual names from $\mathcal A$ are in in $\Delta^{\mathcal I}$ and $\mathcal I$ satisfies all assertions in $\mathcal A$. We call an ABox $\mathcal A$ consistent w.r.t. a TBox $\mathcal T$ if $\mathcal A$ and $\mathcal T$ have a joint model." (p. 6). On signatures it states: "A signature $\Sigma$ is a finite set of concept and role names. We use $\mathsf{sig}(\mathcal T)$ to denote the set of all concept and role names that occur in the TBox $\mathcal T$. An ABox $\mathcal A$ is a $\Sigma$-ABox if all concept and role names in $\mathcal A$ are in $\Sigma$. Moreover, we write $\mathcal A|_\Sigma$ to denote the restriction of an ABox $\mathcal A$ to the assertions that use a symbol from $\Sigma$." (p. 31).

The source's claims beyond the statement above. "This assumption is common both in DLs and in database theory. The results in this paper do not depend on it." (p. 6).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABox](../../../alc-description-logic/abox.md)
- [Conjunctive queries and certain answers over knowledge bases](../../query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, p. 6 (ABoxes, the standard name assumption, models and consistency), and Section 6, p. 31 (signatures, $\Sigma$-ABoxes and $\mathcal A|_\Sigma$).
