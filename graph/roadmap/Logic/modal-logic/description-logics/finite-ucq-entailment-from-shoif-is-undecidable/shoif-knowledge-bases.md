# SHOIF axioms and knowledge bases

Let $\mathbf R$ be the set of [SHOIF roles](shoif-concepts.md) over the role names $N_R$, partitioned into simple role names $\mathbf{R_s}$ and non-simple role names $\mathbf{R_n}$. A *SHOIF axiom* is an expression of one of the following forms:

1. a *general concept inclusion* $C \sqsubseteq D$, where $C$ and $D$ are [SHOIF concepts](shoif-concepts.md);
2. a *role inclusion* $s \sqsubseteq r$, where $s, r \in \mathbf R$, and $r$ is non-simple if $s$ is non-simple;
3. a *functionality axiom* $\mathrm{Fun}(s)$, where $s \in \mathbf R$ is simple;
4. a *transitivity axiom* $\mathrm{Trans}(r)$, where $r \in \mathbf{R_n}$.

One writes $C \equiv D$ for the two axioms $C \sqsubseteq D$ and $D \sqsubseteq C$. A *SHOIF knowledge base* is a set of SHOIF axioms.

The page assumes that a role $r \in N_R$ and its inverse $r^-$ are both *simple* when $r \in \mathbf{R_s}$ and both *non-simple* when $r \in \mathbf{R_n}$; in particular, clause 3 allows $\mathrm{Fun}(r^-)$ for $r \in \mathbf{R_s}$.

## Remarks

The source lists the forms of axioms as "2. $s \sqsubseteq r$, where $s$ and $r$ are $\mathcal{SHOIF}$ roles, and if $s \in \mathbf{R_n}$ then also $r \in \mathbf{R_n}$" (p. 248), "3. $\mathsf{Fun}(s)$ (functionality) for some $s \in \mathbf{R_s}$, 4. $\mathsf{Trans}(r)$ (transitivity) for some $r \in \mathbf{R_n}$." (p. 249), and continues: "As usual, we write $C \equiv D$ to assert both $C \sqsubseteq D$ and $D \sqsubseteq C$. A $\mathcal{SHOIF}$ knowledge base is a set of $\mathcal{SHOIF}$ axioms." (p. 249). Its sets $\mathbf{R_s}$ and $\mathbf{R_n}$ are sets of role names, while its knowledge base $\mathcal K_{\mathbb P}$ contains the axioms "$\mathsf{Fun}(\mathit{next}^-)$" and "$\mathsf{Fun}(\mathit{corr}^-)$" (Axioms (5) and (18), p. 251). The page adds the reading that a role is simple or non-simple as its role name is.

## Depends on

- [SHOIF roles and concepts](shoif-concepts.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section "The Description Logic SHOIF" of the preliminaries, pp. 248–249, and Axioms (5) and (18), p. 251.
