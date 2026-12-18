# Ultimately periodic TEL◯-TBoxes

A [TEL◯-TBox](tel-next-tbox.md) $\mathcal T$ is *ultimately periodic* if for all concept names $A, B \in \mathsf{N_C}(\mathcal T)$ the set

$$
\{ n \in \mathbb Z \mid \mathcal T \models A \sqsubseteq \bigcirc^n B \}
$$

of time shifts $n$ for which $\mathcal T$ [entails](tel-next-entailment.md) $A \sqsubseteq \bigcirc^n B$ is a [semilinear](semilinear-sets-of-integer-vectors.md) subset of $\mathbb Z = \mathbb Z^1$.

## Remarks

The source's claims beyond the statement above. Gutiérrez-Basulto et al. (its reference [27]) proved that TAQA is decidable for ultimately periodic TBoxes, a property they defined through the canonical quasimodel of the TBox; the source, which does not use quasimodels, restates the property through the sets above (Section 2.1, p. 3). Its Proposition A.5 shows that the two definitions agree for every $\mathcal{TEL}^{\bigcirc}$-TBox (Appendix A, p. 10).

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Linear and semilinear sets of integer vectors](semilinear-sets-of-integer-vectors.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph *Query answering and ultimately periodic TBoxes*, p. 3, and Proposition A.5, Appendix A, p. 10. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definition in Section 2, p. 8233.
