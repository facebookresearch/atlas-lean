# Satisfiability of SHN⁺ concepts with respect to a terminology and a role hierarchy

Let $C$ be an [SHN⁺ concept](shn-plus-concepts.md), $\mathcal{R}$ a [role hierarchy](role-hierarchies.md) and $\mathcal{T}$ a [terminology](shn-plus-terminologies.md). Then $C$ is *satisfiable with respect to $\mathcal{T}$ and $\mathcal{R}$* when some [interpretation](shn-plus-interpretations.md) $\mathcal{I}$ satisfies $\mathcal{R}$, is a model of $\mathcal{T}$ and has $C^{\mathcal{I}} \neq \emptyset$.

The page assumes that the concept names are $A_0, A_1, \dots$ and that the role names are $P_0, P_1, \dots$ and $Q_0, Q_1, \dots$, pairwise distinct and one of each for each natural number, with transitive role names $\mathbf{R}_+ = \{Q_0, Q_1, \dots\}$. It also assumes that the triples $(C, \mathcal{R}, \mathcal{T})$ are coded by natural numbers through a coding computable in both directions: the code of a triple is computable from the triple, and from a number one can compute whether it codes a triple and, if it does, the triple. The *satisfiability problem* of SHN⁺ is the set of codes of the triples $(C, \mathcal{R}, \mathcal{T})$ such that $C$ is satisfiable with respect to $\mathcal{T}$ and $\mathcal{R}$.

## Remarks

The source defines satisfiability with respect to a role hierarchy and with respect to a terminology separately: "A concept $C$ is called satisfiable with respect to a role hierarchy $\mathcal{R}$ iff there is some interpretation $\mathcal{I}$ such that $\mathcal{I} \models \mathcal{R}$ and $C^{\mathcal{I}} \neq \emptyset$." (Section 2, p. 241), and "A concept $C$ is satisfiable with respect to $\mathcal{T}$ iff there is a model $\mathcal{I}$ of $\mathcal{T}$ with $C^{\mathcal{I}} \neq \emptyset$." (Definition 2.2, p. 241). It uses satisfiability with respect to both without a separate definition: "Then $C$ is satisfiable w.r.t. $\mathcal{T}$ and $\mathcal{R}$ iff $C \sqcap C_{\mathcal{T}} \sqcap \forall U.C_{\mathcal{T}}$ is satisfiable w.r.t. $\mathcal{R}_U$." (Lemma 2.3, p. 242), and "The $\mathcal{SHN}^+$-concept $A$ is now satisfiable w.r.t. the various axioms" (Section 5, p. 253). The page adds this reading of satisfiability with respect to $\mathcal{T}$ and $\mathcal{R}$: one interpretation is a model of both and gives $C$ a nonempty extension.

The source fixes no sets of names and no coding of instances; the page adds the names $A_i$, $P_i$ and $Q_i$ and the coding above.

## Depends on

- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Interpretations of SHN⁺ concepts](shn-plus-interpretations.md)
- [Terminologies of SHN⁺ concepts](shn-plus-terminologies.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 2 and Definition 2.2, p. 241, Lemma 2.3, p. 242, and Section 5, p. 253.
