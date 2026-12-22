# Σ-extensional TBoxes

Let $\mathcal T$ be an [$\mathcal{ALCFI}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $\Sigma$ a [signature](aboxes-under-the-standard-name-assumption.md). Then $\mathcal T$ is $\Sigma$-*extensional* if, whenever a $\Sigma$-ABox $\mathcal A$ is consistent w.r.t. $\mathcal T$, some model $\mathcal I$ of $\mathcal T$ and $\mathcal A$ satisfies $\Delta^{\mathcal I} = \mathsf{Ind}(\mathcal A)$, $A^{\mathcal I} = \{a \mid A(a) \in \mathcal A\}$ for every concept name $A \in \Sigma$, and $r^{\mathcal I} = \{(a, b) \mid r(a, b) \in \mathcal A\}$ for every role name $r \in \Sigma$.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 6, p. 33 ($\Sigma$-extensional TBoxes).
