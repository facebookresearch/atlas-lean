# TEL◯ with rigid concept names

In TEL◯ with rigid concept names, a set $\mathsf{N_C^{rig}} \subseteq \mathsf{N_C}$ of *rigid concept names* is fixed among the concept names of [TBoxes of TEL◯](tel-next-tbox.md). An [interpretation](tel-next-interpretation.md) $\mathfrak J$ *respects* the rigid concept names if $A^{\mathfrak J,i} = A^{\mathfrak J,0}$ for every $A \in \mathsf{N_C^{rig}}$ and every $i \in \mathbb Z$. With rigid concept names, the models of a knowledge base $(\mathcal T, \mathcal A)$ are its [models](tel-next-entailment.md) that respect the rigid concept names, and $(\mathcal T, \mathcal A)$ entails a fact $\alpha$ if every such model is a model of $\alpha$. A TBox of the [future fragment](future-fragment.md) *extended with rigid concept names* is a TBox of the future fragment, which may contain rigid concept names, read with these models.

The page assumes that $\mathsf{N_C^{rig}}$ and $\mathsf{N_C} \setminus \mathsf{N_C^{rig}}$ are both infinite.

## Remarks

The source's claims beyond the statement above. The source remarks that a definition analogous to that of rigid role names gives rigid concept names, and that in $\mathcal{TEL}^{\bigcirc}$ and $\mathcal{TEL}^{\bigcirc}_{\mathit{lin}}$, but not in $\mathcal{TEL}^{\bigcirc}_{\mathit{future}}$, the concept inclusions $A \sqsubseteq \bigcirc A$ and $A \sqsubseteq \bigcirc^{-1} A$ can simulate them (Section 2.1, p. 2). The source gives no further definition; the page reads the analogy with rigid role names as the condition above, read with the models of TEL◯ knowledge bases, and adds that both sets of concept names are infinite.

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [Interpretations of TEL◯](tel-next-interpretation.md)
- [Models and entailment in TEL◯](tel-next-entailment.md)
- [The future fragment of TEL◯](future-fragment.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph "Semantics", p. 2, and Theorem 26 and its proof, Section 5.1, p. 6. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), has the same sentence in Section 2, p. 8233.
