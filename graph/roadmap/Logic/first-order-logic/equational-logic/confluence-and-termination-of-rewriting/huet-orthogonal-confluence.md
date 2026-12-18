# Huet: confluence of orthogonal rewrite systems

Every left-linear term rewriting system without critical pairs, that is every orthogonal system, is confluent, whether or not it terminates, by the parallel moves lemma.

**Theorem (Huet, 1980).** Let $\mathcal R$ be a term rewriting system over a signature $F$ whose rules $l \to r$ satisfy that $l$ is not a variable and every variable of $r$ occurs in $l$. Suppose $\mathcal R$ is left-linear (no variable occurs twice in any left-hand side) and has no critical pairs (no left-hand side unifies with a non-variable subterm of a left-hand side, except trivially a rule with itself at the root). Then the rewrite relation $\to_{\mathcal R}$ is confluent: whenever $s \to^* t_1$ and $s \to^* t_2$ there is $u$ with $t_1 \to^* u$ and $t_2 \to^* u$. No termination assumption is needed.

## Expansion

Huet proves the parallel moves lemma: the parallel rewrite relation, contracting any set of non-overlapping redexes simultaneously, has the diamond property for orthogonal systems, because a redex contracted in one step either lies inside the substitution part of another redex, where left-linearity allows the residuals to be contracted in parallel, or is disjoint from it. Since parallel rewriting lies between one-step and many-step rewriting, confluence follows from the diamond property by tiling.

Key unstated prerequisites needed before this node is ready for formalization:

- Residuals of redexes under rewriting in left-linear systems
- Parallel rewriting and the diamond property implying confluence

## Depends on

- [The Church–Rosser property is equivalent to confluence](../../term-rewriting/church-rosser-property-and-confluence.md)

## Proof depends on

- [The Church–Rosser property is equivalent to confluence](../../term-rewriting/church-rosser-property-and-confluence.md)

## Sources

- G. Huet, "Confluent reductions: abstract properties and applications to term rewriting systems", Journal of the ACM 27(4) (1980), 797–821, [doi:10.1145/322217.322230](https://doi.org/10.1145/322217.322230) (parallel moves lemma and confluence of left-linear systems without critical pairs).
