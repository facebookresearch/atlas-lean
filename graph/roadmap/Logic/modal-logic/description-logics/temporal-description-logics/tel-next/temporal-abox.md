# Temporal ABoxes

Take the sets $\mathsf{N_I}$ of individual names, $\mathsf{N_C}$ of concept names and $\mathsf{N_R}$ of role names fixed for [TBoxes of TEL◯](tel-next-tbox.md). A *fact* is an expression $A(a, n)$ or $r(a, b, n)$ with $a, b \in \mathsf{N_I}$, $A \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $n \in \mathbb Z$, the *timestamp* of the fact. A *temporal ABox* is a finite set $\mathcal A$ of facts. Its *size* $|\mathcal A|$ is the length, in symbols, of $\mathcal A$ written out with every integer in unary.

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 1, p. 1, and Section 2.1, paragraph "Syntax", p. 2. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definitions in Section 2, p. 8233.
