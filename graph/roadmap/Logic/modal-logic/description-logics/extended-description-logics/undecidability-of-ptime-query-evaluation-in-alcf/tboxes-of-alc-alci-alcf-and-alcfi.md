# TBoxes of ALC, ALCI, ALCF and ALCFI

Let $\mathsf{N_C}$, $\mathsf{N_R}$ and $\mathsf{N_I}$ be countably infinite sets, whose elements are the *concept names*, the *role names* and the *individual names*. The $\mathcal{ALC}$-*concepts* are the [ALC concepts](../../../alc-description-logic/concept.md) formed by the rule

$$C, D ::= \top \mid \bot \mid A \mid C \sqcap D \mid C \sqcup D \mid \neg C \mid \exists r.C \mid \forall r.C$$

with $A \in \mathsf{N_C}$ and $r \in \mathsf{N_R}$. The $\mathcal{ALCI}$-*concepts* are the [ALCI concepts](../circumscription-and-roles/alci-concepts.md): they may also use an *inverse role* $r^-$, for $r \in \mathsf{N_R}$, in place of a role name, and $(r^-)^-$ stands for $r$.

An *interpretation* $\mathcal I = (\Delta^{\mathcal I}, \cdot^{\mathcal I})$ consists of a nonempty set $\Delta^{\mathcal I}$ and a map that sends each $A \in \mathsf{N_C}$ to a set $A^{\mathcal I} \subseteq \Delta^{\mathcal I}$ and each $r \in \mathsf{N_R}$ to a relation $r^{\mathcal I} \subseteq \Delta^{\mathcal I} \times \Delta^{\mathcal I}$, as for the concept and role part of an [interpretation](../../../alc-description-logic/interpretation.md) of $\mathcal{ALC}$. It interprets an inverse role $r^-$ as the converse relation $\{(e, d) \mid (d, e) \in r^{\mathcal I}\}$, and concepts inductively: $\top^{\mathcal I} = \Delta^{\mathcal I}$, $\bot^{\mathcal I} = \varnothing$, $(\neg C)^{\mathcal I} = \Delta^{\mathcal I} \setminus C^{\mathcal I}$, $(C \sqcap D)^{\mathcal I} = C^{\mathcal I} \cap D^{\mathcal I}$, $(C \sqcup D)^{\mathcal I} = C^{\mathcal I} \cup D^{\mathcal I}$, and, for $r$ a role name or the inverse of one,

$$(\exists r.C)^{\mathcal I} = \{d \in \Delta^{\mathcal I} \mid (d, d') \in r^{\mathcal I} \text{ and } d' \in C^{\mathcal I} \text{ for some } d' \in \Delta^{\mathcal I}\},$$

$$(\forall r.C)^{\mathcal I} = \{d \in \Delta^{\mathcal I} \mid d' \in C^{\mathcal I} \text{ for every } d' \in \Delta^{\mathcal I} \text{ with } (d, d') \in r^{\mathcal I}\}.$$

An $\mathcal{ALC}$-*TBox* ($\mathcal{ALCI}$-*TBox*) consists of finitely many *concept inclusions* (CIs) $C \sqsubseteq D$ with $C$ and $D$ $\mathcal{ALC}$-concepts ($\mathcal{ALCI}$-concepts), as in the [TBoxes](../../../alc-description-logic/tbox.md) of $\mathcal{ALC}$. An $\mathcal{ALCF}$-*TBox* ($\mathcal{ALCFI}$-*TBox*) consists of finitely many CIs between $\mathcal{ALC}$-concepts ($\mathcal{ALCI}$-concepts) and of *functionality assertions* $\mathrm{func}(r)$ with $r$ a role name ($r$ a role name or the inverse of one). An interpretation $\mathcal I$ *satisfies* a CI $C \sqsubseteq D$ if $C^{\mathcal I} \subseteq D^{\mathcal I}$, as for [models of ALC TBoxes](../../../alc-description-logic/models-tbox.md), and a functionality assertion $\mathrm{func}(r)$ if $r^{\mathcal I}$ is a partial function: $(d, e) \in r^{\mathcal I}$ and $(d, e') \in r^{\mathcal I}$ imply $e = e'$. A *model* of a TBox $\mathcal T$ is an interpretation that satisfies every CI and every functionality assertion of $\mathcal T$.

## Remarks

The source's claims beyond the statement above. Adding functional roles leaves the concept language unchanged, so the source has no separate $\mathcal{ALCF}$- or $\mathcal{ALCFI}$-concepts (p. 6). Its definition of a model of a TBox mentions only the CIs, and the page reads a model of a TBox as satisfying its functionality assertions as well.

## Depends on

- [Concept](../../../alc-description-logic/concept.md)
- [ALCI concepts](../circumscription-and-roles/alci-concepts.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)
- [TBox](../../../alc-description-logic/tbox.md)
- [Models TBox](../../../alc-description-logic/models-tbox.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 2, pp. 5–6 (concepts, inverse roles, TBoxes, functionality assertions and their semantics).
