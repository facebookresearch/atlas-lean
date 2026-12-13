# Models of SHOIF knowledge bases

Let $\mathcal I$ be a [SHOIF interpretation](shoif-interpretations.md). It *satisfies* a [SHOIF axiom](shoif-knowledge-bases.md) $\alpha$, written $\mathcal I \models \alpha$, when:

- $C^{\mathcal I} \subseteq D^{\mathcal I}$, if $\alpha$ is $C \sqsubseteq D$;
- $s^{\mathcal I} \subseteq r^{\mathcal I}$, if $\alpha$ is $s \sqsubseteq r$;
- for all $\delta, \delta_1, \delta_2 \in \Delta^{\mathcal I}$, $(\delta, \delta_1) \in s^{\mathcal I}$ and $(\delta, \delta_2) \in s^{\mathcal I}$ imply $\delta_1 = \delta_2$, if $\alpha$ is $\mathrm{Fun}(s)$;
- for all $\delta_1, \delta_2, \delta_3 \in \Delta^{\mathcal I}$, $(\delta_1, \delta_2) \in r^{\mathcal I}$ and $(\delta_2, \delta_3) \in r^{\mathcal I}$ imply $(\delta_1, \delta_3) \in r^{\mathcal I}$, if $\alpha$ is $\mathrm{Trans}(r)$.

The interpretation $\mathcal I$ *satisfies* a SHOIF knowledge base $\mathcal K$, written $\mathcal I \models \mathcal K$, when it satisfies every axiom of $\mathcal K$; it is then a *model* of $\mathcal K$. A knowledge base is *consistent*, or *satisfiable*, when it has a model.

## Depends on

- [Interpretations of SHOIF roles and concepts](shoif-interpretations.md)
- [SHOIF axioms and knowledge bases](shoif-knowledge-bases.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Table 1 and the paragraph after the semantics of roles and concepts, p. 249.
