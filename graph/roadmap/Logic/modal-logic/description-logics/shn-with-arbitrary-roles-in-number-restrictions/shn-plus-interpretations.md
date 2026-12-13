# Interpretations of SHN⁺ concepts

An *interpretation* $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ consists of a set $\Delta^{\mathcal{I}}$, the *domain* of $\mathcal{I}$, and a function $\cdot^{\mathcal{I}}$ that maps every [SHN⁺ concept](shn-plus-concepts.md) $C$ to a subset $C^{\mathcal{I}}$ of $\Delta^{\mathcal{I}}$ and every role name $R$ to a relation $R^{\mathcal{I}} \subseteq \Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$ such that, for all concepts $C$ and $D$, role names $R$ and non-negative integers $n$:

- if $R$ is a transitive role name, then $R^{\mathcal{I}} = (R^{\mathcal{I}})^+$, the transitive closure of $R^{\mathcal{I}}$; that is, $R^{\mathcal{I}}$ is transitive;
- $(C \sqcap D)^{\mathcal{I}} = C^{\mathcal{I}} \cap D^{\mathcal{I}}$, $(C \sqcup D)^{\mathcal{I}} = C^{\mathcal{I}} \cup D^{\mathcal{I}}$ and $(\neg C)^{\mathcal{I}} = \Delta^{\mathcal{I}} \setminus C^{\mathcal{I}}$;
- $(\exists R.C)^{\mathcal{I}}$ is the set of $x \in \Delta^{\mathcal{I}}$ for which some $y$ has $(x, y) \in R^{\mathcal{I}}$ and $y \in C^{\mathcal{I}}$, and $(\forall R.C)^{\mathcal{I}}$ is the set of $x \in \Delta^{\mathcal{I}}$ for which every $y$ with $(x, y) \in R^{\mathcal{I}}$ has $y \in C^{\mathcal{I}}$;
- $(\geq n\; R)^{\mathcal{I}}$ is the set of $x$ with $\sharp\{y : (x, y) \in R^{\mathcal{I}}\} \geq n$, and $(\leq n\; R)^{\mathcal{I}}$ is the set of $x$ with $\sharp\{y : (x, y) \in R^{\mathcal{I}}\} \leq n$, where $\sharp M$ is the cardinality of a set $M$.

An interpretation $\mathcal{I}$ *satisfies* a [role hierarchy](role-hierarchies.md) $\mathcal{R}$, written $\mathcal{I} \models \mathcal{R}$, when $R^{\mathcal{I}} \subseteq S^{\mathcal{I}}$ for each axiom $R \sqsubseteq S$ in $\mathcal{R}$; $\mathcal{I}$ is then a *model* of $\mathcal{R}$.

## Remarks

The source defines: "An interpretation $\mathcal{I} = (\Delta^{\mathcal{I}}, \cdot^{\mathcal{I}})$ consists of a set $\Delta^{\mathcal{I}}$, called the domain of $\mathcal{I}$, and a function $\cdot^{\mathcal{I}}$ which maps every concept to a subset of $\Delta^{\mathcal{I}}$ and every role to a subset of $\Delta^{\mathcal{I}} \times \Delta^{\mathcal{I}}$ such that, for all concepts $C$, $D$, roles $R$, $S$, and non-negative integers $n$, the properties in Figure 1 are satisfied, where $\sharp M$ denotes the cardinality of a set $M$. An interpretation satisfies a role hierarchy $\mathcal{R}$ iff $R^{\mathcal{I}} \subseteq S^{\mathcal{I}}$ for each $R \sqsubseteq S \in \mathcal{R}$; we denote this fact by $\mathcal{I} \models \mathcal{R}$ and say that $\mathcal{I}$ is a model of $\mathcal{R}$." (Section 2, p. 241). The page lists the rows of Figure 1 (p. 242) for the constructors of SHN⁺: the transitive role, conjunction, disjunction, negation, the exists and value restrictions and the two number restrictions, as "$R \in \mathbf{R}_+$: $R^{\mathcal{I}} = (R^{\mathcal{I}})^+$", "$\exists R.C$: $\{x \mid \exists y.\langle x, y\rangle \in R^{\mathcal{I}}$ and $y \in C^{\mathcal{I}}\}$", "$\forall R.C$: $\{x \mid \forall y.\langle x, y\rangle \in R^{\mathcal{I}}$ implies $y \in C^{\mathcal{I}}\}$", "${\geq}nR$: $\{x \mid \sharp\{y.\langle x, y\rangle \in R^{\mathcal{I}}\} \geq n\}$" and "${\leq}nR$: $\{x \mid \sharp\{y.\langle x, y\rangle \in R^{\mathcal{I}}\} \leq n\}$". It leaves out the rows of the inverse role and of the qualifying number restrictions, which SHN⁺ does not have, and states the row of the role hierarchy as the satisfaction of a role hierarchy.

## Depends on

- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 2, p. 241 (interpretations and role hierarchies), and Figure 1, p. 242.
