# SROIF⁻ knowledge bases

A *complex role inclusion axiom* is an expression $r_1 \circ \cdots \circ r_n \sqsubseteq r$ with $n \geq 1$ and [SHOIF roles](../shoif-concepts.md) $r_1, \dots, r_n, r \in \mathbf R$; for $n = 1$ it is a role inclusion $r_1 \sqsubseteq r$ of [SHOIF](../shoif-knowledge-bases.md). A [SHOIF interpretation](../shoif-interpretations.md) $\mathcal I$ *satisfies* it when $r_1^{\mathcal I} \circ \cdots \circ r_n^{\mathcal I} \subseteq r^{\mathcal I}$, where $\circ$ is the relational product: $(\delta, \delta'') \in R \circ S$ when $(\delta, \delta') \in R$ and $(\delta', \delta'') \in S$ for some $\delta'$.

A *SROIF⁻ knowledge base* is a set $\mathcal K$ of [SHOIF axioms](../shoif-knowledge-bases.md) and complex role inclusion axioms that satisfies the following *global restrictions*, where roles are simple or non-simple as for [SHOIF axioms](../shoif-knowledge-bases.md):

- *simplicity*: for every complex role inclusion axiom $r_1 \circ \cdots \circ r_n \sqsubseteq r$ of $\mathcal K$, the role $r$ is non-simple if $n > 1$, or if $n = 1$ and $r_1$ is non-simple;
- *regularity*: there is a strict (irreflexive) partial order $\prec$ on $\mathbf R$ such that, for every role $s$ and every $t \in \{s, \mathrm{Inv}(s)\}$, $s \prec t$ holds if and only if $\mathrm{Inv}(s) \prec t$ holds, and every complex role inclusion axiom of $\mathcal K$ has one of the forms $r \circ r \sqsubseteq r$, $\mathrm{Inv}(r) \sqsubseteq r$, $r_1 \circ \cdots \circ r_n \sqsubseteq r$, $r \circ r_1 \circ \cdots \circ r_n \sqsubseteq r$ or $r_1 \circ \cdots \circ r_n \circ r \sqsubseteq r$, with roles $r, r_1, \dots, r_n \in \mathbf R$ and $r_i \prec r$ for $1 \leq i \leq n$.

An interpretation $\mathcal I$ is a *model* of a SROIF⁻ knowledge base $\mathcal K$ when it satisfies every axiom of $\mathcal K$: every complex role inclusion axiom as above, and every other axiom as in [models of SHOIF knowledge bases](../models-of-shoif-knowledge-bases.md).

## Remarks

The source defines: "The description logic $\mathcal{SROIF}^-$ is obtained from $\mathcal{SHOIF}$ by allowing so called complex role inclusion axioms of the form $r_1 \circ \ldots \circ r_n \sqsubseteq r$ for $r_1, \ldots, r_n, r \in \mathbf R$. Semantically, such an axiom is satisfied in an interpretation $\mathcal I$ if $r_1^{\mathcal I} \circ \ldots \circ r_n^{\mathcal I} \sqsubseteq r^{\mathcal I}$, where $\circ$ denotes the relational product (or, in database terms: join). Obviously, role inclusions known from $\mathcal{SHOIF}$ are a special form of such axioms (for $n = 1$)" (p. 253). It states the global restrictions as: "The simplicity constraint requires that, given a role inclusion axiom $r_1 \circ \ldots \circ r_n \sqsubseteq r$, $r$ must be from $\mathbf{R_n}$ if $n > 1$ or if $n = 1$ and $r_1 \in \mathbf{R_n}$. The regularity constraint requires that there be a strict (irreflexive) partial order $\prec$ on $\mathbf R$ such that • for $r \in \{s, \mathsf{Inv}(s)\}$, we have that $s \prec r$ iff $\mathsf{Inv}(s) \prec r$ and • every role incusion axiom is of the form $r \circ r \sqsubseteq r$, $\mathsf{Inv}(r) \sqsubseteq r$, $r_1 \circ \ldots r_n \sqsubseteq r$, $r \circ r_1 \circ \cdots \circ r_n \sqsubseteq r$ or $r_1 \circ \cdots \circ r_n \circ r \sqsubseteq r$ where $r, r_1 \ldots, r_n \in \mathbf R$ and $r_i \prec r$ for $1 \leq i \leq n$." (p. 253). The page writes $\subseteq$ for the inclusion of relations that the source writes $\sqsubseteq$. The source defines models only for SHOIF knowledge bases (p. 249) and uses them for a SROIF⁻ knowledge base in Theorem 12 (p. 253); the page adds the notion of a model of a SROIF⁻ knowledge base.

## Depends on

- [SHOIF roles and concepts](../shoif-concepts.md)
- [SHOIF axioms and knowledge bases](../shoif-knowledge-bases.md)
- [Interpretations of SHOIF roles and concepts](../shoif-interpretations.md)
- [Models of SHOIF knowledge bases](../models-of-shoif-knowledge-bases.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: models of SHOIF knowledge bases, p. 249, and the section "Finite CQ Entailment in SROIF⁻", p. 253.
