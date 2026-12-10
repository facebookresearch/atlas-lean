# Blichfeldt's theorem

Let $E$ be a measurable space with a measure $\mu$, and let $L$ be a countable additive group, with
a $\sigma$-algebra, acting additively on $E$ so that the action map $L \times E \to E$ is measurable
in each variable and $\mu$ is invariant under every translation $x \mapsto v + x$, $v \in L$. Let
$F$ be a fundamental domain of the action for $\mu$: a $\mu$-null-measurable set such that for
$\mu$-almost every $x$ some $v + x$, $v \in L$, lies in $F$, and whose translates $v + F$,
$v \in L$, pairwise meet in $\mu$-null sets. If $S \subseteq E$ is $\mu$-null-measurable and

$$\mu(F) < \mu(S)$$

(measures in $[0, \infty]$), then there are two distinct $x, y \in L$ such that the translates
$x + S$ and $y + S$ intersect.

When $L$ is a subgroup of $E$ acting by translation, the conclusion says that $S$ contains two
distinct points whose difference lies in $L$. For a [lattice](z-lattice.md) in $\mathbb{R}^n$ with
Lebesgue measure, $\mu(F)$ is the [covolume](covolume.md) of $L$
([The covolume is the measure of any fundamental domain](covolume-eq-measure-fundamental-domain.md)).

## Sources

- O. Regev, *Lattices in Computer Science*, Tel Aviv University, Fall 2004, Lecture 1
  ("Introduction"), Theorem 8 (Blichfeldt's theorem for a full-rank lattice in $\mathbb{R}^n$).
