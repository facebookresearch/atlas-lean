# SHN⁺ and SHN concepts

Let $N_C$ be a set of concept names and $\mathbf{R}$ a set of role names with transitive role names $\mathbf{R}_+ \subseteq \mathbf{R}$, as for [role hierarchies](role-hierarchies.md). The *SHN⁺ concepts* form the smallest set such that

1. every concept name is a concept, and
2. if $C$ and $D$ are concepts, $R \in \mathbf{R}$ is a role name and $n$ is a non-negative integer, then $(C \sqcap D)$, $(C \sqcup D)$, $(\neg C)$, $(\forall R.C)$, $(\exists R.C)$, $(\geq n\; R)$ and $(\leq n\; R)$ are concepts.

The concepts $(\geq n\; R)$ and $(\leq n\; R)$ are the *unqualified number restrictions*; in SHN⁺ they may use every role name, transitive or not. Given a role hierarchy $\mathcal{R}$, an SHN⁺ concept is an *SHN concept* when every number restriction in it uses a role name that is [simple](simple-roles.md) with respect to $\mathcal{R}$. Both logics extend the description logic [ALC](../../alc-description-logic/concept.md) by transitive role names, role hierarchies and unqualified number restrictions.

## Remarks

The source introduces its family of logics: "The logics we will discuss are all based on an extension of the well known DL $\mathcal{ALC}$ [45] to include transitively closed primitive roles [43]; we will call this logic $\mathcal{S}$ due to its relationship with the propositional (multi) modal logic $\mathbf{S4}_{(m)}$ [44]. This basic DL is then extended in a variety of ways—see Figure 1 for an overview." (p. 240). Definition 2.1 reads: "The set of $\mathcal{SI}$-concepts is the smallest set such that 1. every concept name is a concept, and, 2. if $C$ and $D$ are concepts and $R$ is an $\mathcal{SI}$-role, then $(C \sqcap D)$, $(C \sqcup D)$, $(\neg C)$, $(\forall R.C)$, and $(\exists R.C)$ are also concepts." (p. 241), and "$\mathcal{SHIQ}$ is obtained from $\mathcal{SHI}$ by allowing, additionally, for qualified number restrictions [26], i.e., for concepts of the form ${\leq}nR.C$ and ${\geq}nR.C$, where $R$ is a simple role, $C$ is a concept, and $n \in \mathbb{N}$. [...] $\mathcal{SHIN}$ is the restriction of $\mathcal{SHIQ}$ allowing only unqualified number restrictions (i.e., concepts of the form ${\leq}nR$ and ${\geq}nR$)" (p. 241). Figure 1 (p. 242) marks the inverse role with the letter $\mathcal{I}$ and the unqualified number restrictions with the letter $\mathcal{N}$.

Section 5 names the two logics without defining them further: "In this section we will show that, even for the simpler $\mathcal{SHN}$ logic, allowing arbitrary roles in number restrictions leads to undecidability, while decidability for the corresponding variant of $\mathcal{SHIF}$ is still an open problem. For convenience, we will refer to $\mathcal{SHN}$ with arbitrary roles in number restrictions as $\mathcal{SHN}^+$." (p. 252). The page reads SHN as SHIN without inverse roles, so that its roles are the role names, and SHN⁺ as SHN with number restrictions on every role name; the page adds this reading.

## Depends on

- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Simple roles](simple-roles.md)
- [Concept](../../alc-description-logic/concept.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 2 and Definition 2.1, pp. 240–241, Figure 1, p. 242, and Section 5, p. 252.
