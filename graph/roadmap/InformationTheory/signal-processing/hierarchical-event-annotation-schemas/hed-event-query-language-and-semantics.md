# Group-scoped taxonomic query language over HED event streams

The HED query language combines taxonomic subsumption predicates, group-scoped conjunctions that require co-occurrence inside a single parenthesized tag group (excluding the top-level event wrapper), and Boolean connectives.

**Definition.** Fix a finite HED schema $\mathcal{S} = (V, E, \rho, \mathrm{Attr}, \mathrm{Unit})$. The **group-scoped taxonomic query language** $\mathcal{Q}(\mathcal{S})$ is generated inductively by

$$
Q ::= q_v \mid [Q_1 \wedge \dots \wedge Q_r] \mid Q_1 \wedge Q_2 \mid Q_1 \vee Q_2 \mid \neg Q \qquad (v \in V,\; r \ge 1).
$$

Define the satisfaction relation $x \models_{\mathcal{S}} Q$ on expanded HED items and events $x \in \mathcal{I}_{\mathrm{HED}} \cup \mathcal{T}_{\mathrm{HED}}$ recursively by:

1. **Atomic taxonomic match:** $x \models_{\mathcal{S}} q_v$ iff $x$ contains at least one atomic leaf $\mathrm{Atom}(\tau)$ with $\tau \preceq_{\mathcal{S}} v$;

2. **Group-scoped conjunction:** $x \models_{\mathcal{S}} [Q_1 \wedge \dots \wedge Q_r]$ iff there exists a **parenthesized tag-group node** $g = \mathrm{Group}(c_1, \dots, c_m)$ occurring in $x$ (never the top-level $\mathrm{Event}$ root itself) such that $g \models_{\mathcal{S}} Q_j$ for every $j \in \{1, \dots, r\}$;

3. **Boolean connectives:** $x \models_{\mathcal{S}} Q_1 \wedge Q_2$, $Q_1 \vee Q_2$, $\neg Q$ are interpreted by standard classical Boolean semantics.

On a temporally valid event stream $\mathcal{E} = \{(t_k, d_k, e_k)\}_{k=1}^N$ with canonical expanded contextualized event trees $\hat{e}_k$, the **query denotation** is

$$
\llbracket Q \rrbracket_{\mathcal{S}}(\mathcal{E}) = \bigl\{k \in \{1, \dots, N\} : \hat{e}_k \models_{\mathcal{S}} Q\bigr\}.
$$

## Depends on

- [Taxonomic subsumption on DAG ontologies and HED syntax trees](dag-taxonomy-subsumption-preorder.md)
- [Time-stamped experimental event stream and active temporal context](timestamped-experimental-event-stream.md)

## Proof depends on

- [Taxonomic subsumption on DAG ontologies and HED syntax trees](dag-taxonomy-subsumption-preorder.md)
- [Time-stamped experimental event stream and active temporal context](timestamped-experimental-event-stream.md)

## Sources

- K. Robbins, D. Truong, A. Jones, I. Callanan and S. Makeig, "Building FAIR functionality: annotating events in time series data using Hierarchical Event Descriptors (HED)", *Neuroinformatics* 20 (2022), 463–481, Section 3, [doi:10.1007/s12021-021-09537-4](https://doi.org/10.1007/s12021-021-09537-4).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Section 3.2.7.1, [03_HED_formats.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md), and Section 5.5, [05_Advanced_annotation.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/05_Advanced_annotation.md).
