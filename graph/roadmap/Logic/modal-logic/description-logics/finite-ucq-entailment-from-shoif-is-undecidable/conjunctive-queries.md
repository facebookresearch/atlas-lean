# Conjunctive queries and their matches in SHOIF interpretations

Let $N_V$ be a countably infinite set of *variables*, disjoint from the sets $N_C$, $N_R$ and $N_I$ of concept, role and individual names of [SHOIF](shoif-concepts.md). A *term* is a variable or an individual name. An *atom* is either a *concept atom* $A(t)$, for a concept name $A \in N_C$ and a term $t$, or a *role atom* $r(t, t')$, for a role name $r \in N_R$ and terms $t$ and $t'$. A *conjunctive query* (CQ) is a nonempty set of atoms.

Let $q$ be a CQ and let $\mathcal I$ be a [SHOIF interpretation](shoif-interpretations.md). An *evaluation* is a total function $\pi$ from the terms that occur in $q$ to $\Delta^{\mathcal I}$ with $\pi(a) = a^{\mathcal I}$ for every individual name $a$ that occurs in $q$. One writes $\mathcal I \models^{\pi} A(t)$ when $\pi(t) \in A^{\mathcal I}$, $\mathcal I \models^{\pi} r(t, t')$ when $(\pi(t), \pi(t')) \in r^{\mathcal I}$, and $\mathcal I \models^{\pi} q$ when $\mathcal I \models^{\pi} \gamma$ for every atom $\gamma \in q$. The interpretation $\mathcal I$ *satisfies* $q$, written $\mathcal I \models q$, when $\mathcal I \models^{\pi} q$ for some evaluation $\pi$; such a $\pi$ is a *match* for $q$ in $\mathcal I$.

## Depends on

- [SHOIF roles and concepts](shoif-concepts.md)
- [Interpretations of SHOIF roles and concepts](shoif-interpretations.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section "(Unions of) Conjunctive Queries" of the preliminaries, p. 249.
