# Interpretations of SHN⁺ concepts

An *interpretation* $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ is a pair of a set $\Delta^{\mathcal{I}}$, its *domain*, and a map $\cdot^{\mathcal{I}}$ that assigns to each [SHN⁺ concept](shn-plus-concepts.md) $C$ a subset $C^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}}$ and to each role name $R$ a binary relation $R^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$, subject to the following conditions for all concepts $C$ and $D$, role names $R$ and non-negative integers $n$:

- if $R$ is a transitive role name, then $R^{\mathcal{I}} = (R^{\mathcal{I}})^+$, the transitive closure of $R^{\mathcal{I}}$; that is, $R^{\mathcal{I}}$ is transitive;
- $(C \sqcap D)^{\mathcal{I}} = C^{\mathcal{I}} \cap D^{\mathcal{I}}$, $(C \sqcup D)^{\mathcal{I}} = C^{\mathcal{I}} \cup D^{\mathcal{I}}$ and $(\neg C)^{\mathcal{I}} = \Delta^{\mathcal{I}} \setminus C^{\mathcal{I}}$;
- $(\exists R.C)^{\mathcal{I}}$ is the set of $x \in \Delta^{\mathcal{I}}$ for which some $y$ has $(x, y) \in R^{\mathcal{I}}$ and $y \in C^{\mathcal{I}}$, and $(\forall R.C)^{\mathcal{I}}$ is the set of $x \in \Delta^{\mathcal{I}}$ for which every $y$ with $(x, y) \in R^{\mathcal{I}}$ has $y \in C^{\mathcal{I}}$;
- $(\geq n\; R)^{\mathcal{I}}$ is the set of $x$ with $\sharp\{y : (x, y) \in R^{\mathcal{I}}\} \geq n$, and $(\leq n\; R)^{\mathcal{I}}$ is the set of $x$ with $\sharp\{y : (x, y) \in R^{\mathcal{I}}\} \leq n$, with $\sharp M$ the cardinality of $M$.

An interpretation $\mathcal{I}$ *satisfies* a [role hierarchy](role-hierarchies.md) $\mathcal{R}$, written $\mathcal{I} \models \mathcal{R}$, when $R^{\mathcal{I}} \subseteq S^{\mathcal{I}}$ for each axiom $R \sqsubseteq S$ in $\mathcal{R}$; $\mathcal{I}$ is then a *model* of $\mathcal{R}$.

## Remarks

The statement follows the source's definitions of interpretations and of the satisfaction of a role hierarchy (Section 2, p. 241) and the rows of Figure 1 (p. 242) for the constructors of SHN⁺: the transitive role, conjunction, disjunction, negation, the exists and value restrictions and the two number restrictions. It leaves out the rows of the inverse role and of the qualifying number restrictions, which SHN⁺ does not have, and states the row of the role hierarchy as the satisfaction of a role hierarchy.

## Depends on

- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 2, p. 241 (interpretations and role hierarchies), and Figure 1, p. 242.
