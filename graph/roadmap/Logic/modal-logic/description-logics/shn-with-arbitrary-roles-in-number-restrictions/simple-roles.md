# Simple roles

Let $\mathcal{R}$ be a [role hierarchy](role-hierarchies.md) over the role names $\mathbf{R}$, of which those in $\mathbf{R}_+ \subseteq \mathbf{R}$ are transitive, and let $\sqsubseteq^*$ be its sub-role relation. A role name $R$ is *simple* when neither $R$ itself nor any of its sub-roles is transitive: $R \notin \mathbf{R}_+$, and no $S \in \mathbf{R}_+$ has $S \sqsubseteq^* R$.

## Remarks

The statement is the definition of simple roles in Definition 2.1 of the source (p. 241), which leaves implicit the role hierarchy whose sub-role relation it uses. The page names the role hierarchy and states the definition for role names.

## Depends on

- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Definition 2.1, p. 241.
