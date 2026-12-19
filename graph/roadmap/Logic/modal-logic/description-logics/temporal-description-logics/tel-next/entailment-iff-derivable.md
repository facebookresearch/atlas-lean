# Entailment in TEL◯ coincides with derivability

For every [TEL◯-TBox](tel-next-tbox.md) $\mathcal T$, every [temporal ABox](temporal-abox.md) $\mathcal A$, all concept names $A, B \in \mathsf{N_C}$, every individual name $a \in \mathsf{N_I}$ and all integers $n, k \in \mathbb Z$:

1. $(\mathcal T, \mathcal A) \models A(a, n)$ if and only if $(\mathcal T, \mathcal A) \vdash A(a, n)$;
2. $\mathcal T \models A \sqsubseteq \bigcirc^n B$ if and only if $(\mathcal T, \{A(a, k)\}) \vdash B(a, k + n)$.

Here $\models$ is [entailment in TEL◯](tel-next-entailment.md) and $\vdash$ is [derivability](tel-next-derivation.md) by rules (2)–(6) of the source.

## Remarks

The source's claims beyond the statement above. The source says that the proposition follows easily from the canonical model of a TEL◯ knowledge base, which it constructs like the canonical model for temporal DL-Lite in its references [4, 5] (Section 2.1, p. 2). It proves the proposition in Appendix B (pp. 10–11).

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Temporal ABoxes](temporal-abox.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [Derivations from TEL◯ knowledge bases](tel-next-derivation.md)

## Proof depends on

None.

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Proposition 2, Section 2.1, p. 2, with its proof in Appendix B, Lemmas B.1–B.3, pp. 10–11.
