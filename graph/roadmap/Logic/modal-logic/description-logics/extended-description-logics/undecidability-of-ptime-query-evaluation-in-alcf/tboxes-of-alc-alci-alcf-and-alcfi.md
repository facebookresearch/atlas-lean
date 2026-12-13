# TBoxes of ALC, ALCI, ALCF and ALCFI

Let $\mathsf{N_C}$, $\mathsf{N_R}$ and $\mathsf{N_I}$ be countably infinite sets of *concept names*, *role names* and *individual names*. The $\mathcal{ALC}$-*concepts* are the [ALC concepts](../../../alc-description-logic/concept.md) formed by the rule

$$C, D ::= \top \mid \bot \mid A \mid C \sqcap D \mid C \sqcup D \mid \neg C \mid \exists r.C \mid \forall r.C$$

with $A \in \mathsf{N_C}$ and $r \in \mathsf{N_R}$. The $\mathcal{ALCI}$-*concepts* are the [ALCI concepts](../circumscription-and-roles/alci-concepts.md): they may also use an *inverse role* $r^-$, for $r \in \mathsf{N_R}$, in place of a role name, and $(r^-)^-$ stands for $r$.

An *interpretation* $\mathcal I = (\Delta^{\mathcal I}, \cdot^{\mathcal I})$ consists of a nonempty set $\Delta^{\mathcal I}$ and a map that sends each $A \in \mathsf{N_C}$ to a set $A^{\mathcal I} \subseteq \Delta^{\mathcal I}$ and each $r \in \mathsf{N_R}$ to a relation $r^{\mathcal I} \subseteq \Delta^{\mathcal I} \times \Delta^{\mathcal I}$, as for the concept and role part of an [interpretation](../../../alc-description-logic/interpretation.md) of $\mathcal{ALC}$. It interprets an inverse role $r^-$ as the converse relation $\{(e, d) \mid (d, e) \in r^{\mathcal I}\}$, and concepts inductively: $\top^{\mathcal I} = \Delta^{\mathcal I}$, $\bot^{\mathcal I} = \varnothing$, $(\neg C)^{\mathcal I} = \Delta^{\mathcal I} \setminus C^{\mathcal I}$, $(C \sqcap D)^{\mathcal I} = C^{\mathcal I} \cap D^{\mathcal I}$, $(C \sqcup D)^{\mathcal I} = C^{\mathcal I} \cup D^{\mathcal I}$, and, for $r$ a role name or an inverse role,

$$(\exists r.C)^{\mathcal I} = \{d \in \Delta^{\mathcal I} \mid (d, d') \in r^{\mathcal I} \text{ and } d' \in C^{\mathcal I} \text{ for some } d' \in \Delta^{\mathcal I}\},$$

$$(\forall r.C)^{\mathcal I} = \{d \in \Delta^{\mathcal I} \mid d' \in C^{\mathcal I} \text{ for every } d' \in \Delta^{\mathcal I} \text{ with } (d, d') \in r^{\mathcal I}\}.$$

An $\mathcal{ALC}$-*TBox* ($\mathcal{ALCI}$-*TBox*) is a finite set of *concept inclusions* (CIs) $C \sqsubseteq D$ with $C$ and $D$ $\mathcal{ALC}$-concepts ($\mathcal{ALCI}$-concepts), as in the [TBoxes](../../../alc-description-logic/tbox.md) of $\mathcal{ALC}$. An $\mathcal{ALCF}$-*TBox* ($\mathcal{ALCFI}$-*TBox*) is a finite set of CIs between $\mathcal{ALC}$-concepts ($\mathcal{ALCI}$-concepts) and of *functionality assertions* $\mathrm{func}(r)$ with $r$ a role name ($r$ a role name or an inverse role). An interpretation $\mathcal I$ *satisfies* a CI $C \sqsubseteq D$ if $C^{\mathcal I} \subseteq D^{\mathcal I}$, as for [models of ALC TBoxes](../../../alc-description-logic/models-tbox.md), and a functionality assertion $\mathrm{func}(r)$ if $r^{\mathcal I}$ is a partial function: $(d, e) \in r^{\mathcal I}$ and $(d, e') \in r^{\mathcal I}$ imply $e = e'$. It is a *model* of a TBox $\mathcal T$ if it satisfies every CI and every functionality assertion of $\mathcal T$.

## Remarks

The source states: "Let $\mathsf{N_C}$, $\mathsf{N_R}$, and $\mathsf{N_I}$ denote countably infinite sets of concept names, role names, and individual names, respectively." (p. 5), "$\mathcal{ALCI}$-concepts admit, in addition, inverse roles from the set $\mathsf{N}^-_{\mathsf R} = \{r^- \mid r \in \mathsf{N_R}\}$, which can be used in place of role names." (p. 6), and "An $\mathcal{ALC}$-TBox is a finite set of concept inclusions (CIs) $C \sqsubseteq D$, where $C, D$ are $\mathcal{ALC}$ concepts, and $\mathcal{ALCI}$-TBoxes are defined analogously. An $\mathcal{ALCF}$-TBox (resp. $\mathcal{ALCFI}$-TBox) is an $\mathcal{ALC}$-TBox (resp. $\mathcal{ALCI}$-TBox) that additionally admits functionality assertions $\mathrm{func}(r)$, where $r \in \mathsf{N_R}$ (resp. $r \in \mathsf{N_R} \cup \mathsf{N}^-_{\mathsf R}$), declaring that $r$ is interpreted as a partial function." (p. 6). It defines: "An interpretation $\mathcal I$ satisfies a CI $C \sqsubseteq D$ if $C^{\mathcal I} \subseteq D^{\mathcal I}$, an assertion $A(a)$ if $a \in A^{\mathcal I}$, an assertion $r(a, b)$ if $(a, b) \in r^{\mathcal I}$, and a functionality assertion $\mathrm{func}(r)$ if $r^{\mathcal I}$ is a partial function." (p. 6), and "An interpretation $\mathcal I$ is a model of a TBox $\mathcal T$ if it satisfies all CIs in $\mathcal T$" (p. 6). The page reads a model of a TBox as satisfying its functionality assertions as well.

The source's claims beyond the statement above. "Note that there is no such thing as an $\mathcal{ALCF}$-concept or an $\mathcal{ALCFI}$-concept, as the extension with functional roles does not change the concept language." (p. 6).

## Depends on

- [Concept](../../../alc-description-logic/concept.md)
- [ALCI concepts](../circumscription-and-roles/alci-concepts.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)
- [TBox](../../../alc-description-logic/tbox.md)
- [Models TBox](../../../alc-description-logic/models-tbox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, pp. 5–6 (concepts, inverse roles, TBoxes, functionality assertions and their semantics).
