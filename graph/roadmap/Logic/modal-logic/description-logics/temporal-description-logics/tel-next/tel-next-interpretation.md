# Interpretations of TEL◯

An *interpretation* is a structure $\mathfrak J = (\Delta^{\mathfrak J}, (\mathcal I_i)_{i \in \mathbb Z})$ in which each $\mathcal I_i = (\Delta^{\mathfrak J}, \cdot^{\mathcal I_i})$ is an [ALC interpretation](../../../alc-description-logic/interpretation.md) with domain $\Delta^{\mathfrak J}$ for the names of [TBoxes of TEL◯](tel-next-tbox.md), such that

- $\mathsf{N_I} \subseteq \Delta^{\mathfrak J}$ and $a^{\mathcal I_i} = a$ for every $a \in \mathsf{N_I}$ (the *standard name assumption*);
- $A^{\mathcal I_i} \subseteq \Delta^{\mathfrak J}$ for every $A \in \mathsf{N_C}$ and $r^{\mathcal I_i} \subseteq \Delta^{\mathfrak J} \times \Delta^{\mathfrak J}$ for every $r \in \mathsf{N_R}$;
- $r^{\mathcal I_i} = r^{\mathcal I_0}$ for every rigid role name $r \in \mathsf{N_R^{rig}}$ and every $i \in \mathbb Z$.

Writing $\cdot^{\mathfrak J, i}$ for $\cdot^{\mathcal I_i}$, the interpretation extends to the concepts of TEL◯-TBoxes by

$$
(\bigcirc^n A)^{\mathfrak J,i} = A^{\mathfrak J,i+n}, \qquad (A \sqcap B)^{\mathfrak J,i} = A^{\mathfrak J,i} \cap B^{\mathfrak J,i}, \qquad (\exists r.A)^{\mathfrak J,i} = \{ d \mid \text{there is } e \in A^{\mathfrak J,i} \text{ with } (d,e) \in r^{\mathfrak J,i} \}
$$

for all $A, B \in \mathsf{N_C}$, $r \in \mathsf{N_R}$ and $n, i \in \mathbb Z$.

## Remarks

The source states: "An *interpretation* $\mathfrak J$ is a structure $(\Delta^{\mathfrak J}, (\mathcal I_i)_{i\in\mathbb Z})$ where each $\mathcal I_i=(\Delta^{\mathfrak J},\cdot^{\mathcal I_i})$ is a classical DL interpretation with domain $\Delta^{\mathfrak J}$: for every $a\in\mathsf{N_I}$, $a^{\mathcal I_i}=a$ (*standard name assumption*, assuming that $\mathsf{N_I}\subseteq\Delta^{\mathfrak J}$), for every $A\in\mathsf{N_C}$, $A^{\mathcal I_i}\subseteq \Delta^{\mathfrak J}$, and for every $r\in\mathsf{N_R}$, $r^{\mathcal I_i}\subseteq \Delta^{\mathfrak J}\times\Delta^{\mathfrak J}$. Moreover, for every $r \in \mathsf{N_R^{rig}}$, $r^{\mathcal I_i}=r^{\mathcal I_0}$ for every $i\in\mathbb Z$." (Section 2.1, paragraph "Semantics", p. 2), and "The interpretation function $\cdot^{\mathcal I_i}$ is often written as $\cdot^{\mathfrak J,i}$ and is extended to interpret complex concepts as expected" (p. 2).

## Depends on

- [TBoxes of the temporal description logic TEL◯](tel-next-tbox.md)
- [ALC interpretation](../../../alc-description-logic/interpretation.md)

## Sources

- C. Bourgaux, A. Gnatenko and M. Thomazo, "Analysing temporal reasoning in description logics using formal grammars", in *ECAI 2025*, Frontiers in Artificial Intelligence and Applications, IOS Press, 2025, doi:[10.3233/FAIA251004](https://doi.org/10.3233/FAIA251004); read in its extended version [arXiv:2508.00575v1](https://arxiv.org/abs/2508.00575v1), whose numbering and page numbers are used: Section 2.1, paragraph "Semantics", p. 2. The authors' extended abstract in *Proceedings of IJCAI 2026*, pp. 8232–8236, doi:[10.24963/ijcai.2026/918](https://doi.org/10.24963/ijcai.2026/918), gives the same definition in Section 2, p. 8233.
