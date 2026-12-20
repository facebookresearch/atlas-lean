# SHN⁺ and SHN concepts

Fix the sets $N_C$ of concept names, $\mathbf{R}$ of role names and $\mathbf{R}_+ \subseteq \mathbf{R}$ of transitive role names, as for [role hierarchies](role-hierarchies.md). The set of *SHN⁺ concepts* is the least set that

1. contains each concept name, and
2. contains $(C \sqcap D)$, $(C \sqcup D)$, $(\neg C)$, $(\forall R.C)$, $(\exists R.C)$, $(\geq n\; R)$ and $(\leq n\; R)$ whenever it contains $C$ and $D$, for each role name $R \in \mathbf{R}$ and each non-negative integer $n$.

The concepts $(\geq n\; R)$ and $(\leq n\; R)$ are the *unqualified number restrictions*; in SHN⁺ they may use every role name, transitive or not. Given a role hierarchy $\mathcal{R}$, an SHN⁺ concept is an *SHN concept* when every number restriction in it uses a role name that is [simple](simple-roles.md) with respect to $\mathcal{R}$. Both logics extend the description logic [ALC](../../alc-description-logic/concept.md) by transitive role names, role hierarchies and unqualified number restrictions.

## Remarks

The source builds all its logics on the description logic $\mathcal{ALC}$ extended by transitive primitive roles, a logic it calls $\mathcal{S}$ after its link with the multimodal logic $\mathbf{S4}_{(m)}$, and extends $\mathcal{S}$ in the ways that Figure 1 summarizes (Section 2, p. 240). Definition 2.1 builds the $\mathcal{SI}$-concepts from the concept names by conjunction, disjunction, negation and the value and exists restrictions $\forall R.C$ and $\exists R.C$ over $\mathcal{SI}$-roles $R$; it obtains $\mathcal{SHIQ}$ from $\mathcal{SHI}$ by adding the qualified number restrictions ${\leq}nR.C$ and ${\geq}nR.C$ for simple roles $R$, concepts $C$ and $n \in \mathbb{N}$, and defines $\mathcal{SHIN}$ as the restriction of $\mathcal{SHIQ}$ to the unqualified number restrictions ${\leq}nR$ and ${\geq}nR$ (p. 241). Figure 1 (p. 242) marks the inverse role with the letter $\mathcal{I}$ and the unqualified number restrictions with the letter $\mathcal{N}$.

Section 5 names the two logics without defining them further: it shows that number restrictions on arbitrary roles make even the simpler logic $\mathcal{SHN}$ undecidable, notes that the decidability of the analogous variant of $\mathcal{SHIF}$ is open, and writes $\mathcal{SHN}^+$ for $\mathcal{SHN}$ extended by number restrictions on arbitrary roles (p. 252). The page reads SHN as SHIN without inverse roles, so that its roles are the role names, and SHN⁺ as SHN with number restrictions on every role name; the page adds this reading.

## Depends on

- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Simple roles](simple-roles.md)
- [Concept](../../alc-description-logic/concept.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 2 and Definition 2.1, pp. 240–241, Figure 1, p. 242, and Section 5, p. 252.
