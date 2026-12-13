# Temporal ABoxes

With the individual names $\mathsf{N_I}$, concept names $\mathsf{N_C}$ and role names $\mathsf{N_R}$ of [TBoxes of TEL◯](tel-next-tbox.md), a *fact* is an expression $A(a, n)$ or $r(a, b, n)$ with $a, b \in \mathsf{N_I}$, $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $n \in \mathbb Z$, the *timestamp* of the fact. A *temporal ABox* is a finite set $\mathcal A$ of facts. Its *size* $|\mathcal A|$ is the number of symbols needed to write it down, with integers written in unary.

## Remarks

The source states: "A *fact* is an expression of the form $A(a, n)$ or $r(a, b, n)$, where $a, b \in \mathsf{N_I}$, $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$, and $n \in \mathbb Z$. A *(temporal) ABox* (data instance) $\mathcal A$ is a finite set of facts." (Section 2.1, p. 2), and "The *size* $|\mathcal T|$ of $\mathcal T$ (resp. $|\mathcal A|$ of $\mathcal A$) is the number of symbols needed to write it down, with integers encoded in *unary*." (p. 2). Its introduction says: "In $\mathcal{TEL}$, the ABox facts are associated with *timestamps*" (Section 1, p. 1).

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definitions in Section 2, p. 8233.
