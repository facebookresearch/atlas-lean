# Taxonomic subsumption on DAG ontologies and HED syntax trees

Subsumption on a finite DAG ontology is the reflexive-transitive closure of the child-to-parent is-a relation, lifted structurally to HED atoms, parenthesized groups, and top-level events while preserving group boundaries.

**Definition.** Let $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$ be a finite DAG taxonomy schema (covering single-inheritance HED trees as well as multiple-inheritance DAG ontologies).

1. **Atomic node and tag subsumption:** Write $u \preceq_{\mathcal{S}} v$ ($u$ is subsumed by $v$, i.e. $u$ is-a $v$) if there exists a directed path of length $\ge 0$ from $v$ down to $u$ in the parent-to-child DAG $(V, E)$ (equivalently $(u, v) \in (E^{-1})^*$). For valued or extended atomic tags $u / s$ attached beneath $u \in V$ ($s$ a nonempty slash-separated suffix), define $u / s \preceq_{\mathcal{S}} v$ whenever $u \preceq_{\mathcal{S}} v$, and $u / s_1 \preceq_{\mathcal{S}} u / s_2$ whenever $s_2$ is a slash-prefix of $s_1$ (and for unextended nodes $u \preceq_{\mathcal{S}} v$ as above).

2. **Sort-preserving structural tree subsumption:** Lift $\preceq_{\mathcal{S}}$ inductively to items $\mathcal{I}_{\mathrm{HED}}$ and events $\mathcal{T}_{\mathrm{HED}}$ preserving the distinction between atoms, parenthesized groups, and top-level events:
   - $\mathrm{Atom}(\tau_1) \preceq_{\mathcal{S}} \mathrm{Atom}(\tau_2)$ iff $\tau_1 \preceq_{\mathcal{S}} \tau_2$;
   - $\mathrm{Group}(a_1, \dots, a_m) \preceq_{\mathcal{S}} \mathrm{Group}(b_1, \dots, b_r)$ iff for every $j \in \{1, \dots, r\}$ there exists $i \in \{1, \dots, m\}$ with $a_i \preceq_{\mathcal{S}} b_j$;
   - $\mathrm{Event}(a_1, \dots, a_m) \preceq_{\mathcal{S}} \mathrm{Event}(b_1, \dots, b_r)$ iff for every $j \in \{1, \dots, r\}$ there exists $i \in \{1, \dots, m\}$ with $a_i \preceq_{\mathcal{S}} b_j$.

No atom is comparable with a parenthesized group, ensuring that structural subsumption never collapses group boundaries.

## Depends on

- [Formal Hierarchical Event Descriptor (HED) taxonomy schema](hed-taxonomy-schema-dag.md)
- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Proof depends on

- [Formal Hierarchical Event Descriptor (HED) taxonomy schema](hed-taxonomy-schema-dag.md)
- [Formal context-free grammar for parenthesized HED tag strings](hed-tag-string-grammar.md)

## Related topics

- [Is Subsumed By](../../../Logic/modal-logic/alc-description-logic/is-subsumed-by.md)

## Sources

- F. Baader, D. Calvanese, D. L. McGuinness, D. Nardi and P. F. Patel-Schneider (eds.), *The Description Logic Handbook: Theory, Implementation, and Applications*, 2nd ed., Cambridge University Press, 2007, Section 2.2, [doi:10.1017/CBO9780511711787](https://doi.org/10.1017/CBO9780511711787).
- K. Robbins, D. Truong, A. Jones, I. Callanan and S. Makeig, "Building FAIR functionality: annotating events in time series data using Hierarchical Event Descriptors (HED)", *Neuroinformatics* 20 (2022), 463–481, Section 2, [doi:10.1007/s12021-021-09537-4](https://doi.org/10.1007/s12021-021-09537-4).
