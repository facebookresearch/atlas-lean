# Terminologies of SHN⁺ concepts

A *terminology* $\mathcal{T}$ is a finite set $\{C_1 \sqsubseteq D_1, \dots, C_n \sqsubseteq D_n\}$ of *general concept inclusion axioms* $C_i \sqsubseteq D_i$, where the $C_i$ and $D_i$ are [SHN⁺ concepts](shn-plus-concepts.md). An [interpretation](shn-plus-interpretations.md) $\mathcal{I}$ is a *model* of $\mathcal{T}$ when $C_i^{\mathcal{I}} \subseteq D_i^{\mathcal{I}}$ for every axiom $C_i \sqsubseteq D_i$ in $\mathcal{T}$. The page assumes that the axioms of a terminology are made of SHN⁺ concepts.

## Remarks

Definition 2.2 of the source reads: "A terminology $\mathcal{T}$ is a finite set of general concept inclusion axioms, $\mathcal{T} = \{C_1 \sqsubseteq D_1, \dots, C_n \sqsubseteq D_n\}$, where $C_i$, $D_i$ are arbitrary $\mathcal{SHIF}$-concepts. An interpretation $\mathcal{I}$ is said to be a model of $\mathcal{T}$ iff $C_i^{\mathcal{I}} \subseteq D_i^{\mathcal{I}}$ holds for all $C_i \sqsubseteq D_i \in \mathcal{T}$." (p. 241). Section 5 uses such axioms with $\mathcal{SHN}^+$-concepts: "applying such conditions throughout the grid is also simple in a logic such as $\mathcal{SHN}^+$ which can deal with arbitrary axioms" and "A complete specification of the grid is given by the following axioms:" (p. 253). The page adds the assumption that the concepts of the axioms are SHN⁺ concepts, as Section 5 uses them, in place of the $\mathcal{SHIF}$-concepts of Definition 2.2.

## Depends on

- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Interpretations of SHN⁺ concepts](shn-plus-interpretations.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Definition 2.2, p. 241, and Section 5, p. 253.
