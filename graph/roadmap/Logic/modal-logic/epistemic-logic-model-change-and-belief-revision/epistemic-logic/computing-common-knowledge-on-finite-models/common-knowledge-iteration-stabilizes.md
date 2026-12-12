# The iteration stabilizes within the number of worlds

For an epistemic model with a finite set $W$ of worlds, a finite set $G$ of agents and $S \subseteq W$,
the [common-knowledge stages](common-knowledge-stages.md) satisfy $X_{k+1} = X_k$ for some $k \le |W|$,
and from then on the stages are constant. Hence the iteration terminates after at most $|W| + 1$ steps.

## Depends on

- [Finite stages of the common-knowledge iteration](common-knowledge-stages.md)

## Proof depends on

- [The common-knowledge stages form a decreasing chain](common-knowledge-stages-decrease.md)
- [The common-knowledge stage operator is monotone](common-knowledge-stage-operator-is-monotone.md)

## Informally uses

- [Greatest fixed point of a finset map by finite iteration](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin.md)
  and [Finite iteration from the whole type reaches a fixed point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin-fixed.md),
  for the second route in the proof outline below, which reads the statement off the general
  finite greatest-fixed-point computation instead of counting directly. The first route needs
  neither.

## Proof outline

The [stages decrease](common-knowledge-stages-decrease.md), so $X_0 \supseteq X_1 \supseteq \cdots$ is a chain of subsets of the finite set $W$. As long as no two consecutive stages are equal, each step removes at least one world, so after at most $|W|$ strict steps the chain can decrease no further and some $k \le |W|$ has $X_{k+1} = X_k$. Once two consecutive stages agree, every later stage equals them, since each is determined by its predecessor.

The same conclusion is an instance of the general [finite greatest-fixed-point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin.md) computation applied to the [monotone operator](common-knowledge-stage-operator-is-monotone.md) $F(X) = S \cap E_G(X)$, whose iterates from the whole of $W$ [reach a fixed point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin-fixed.md) after $|W|$ applications. That computation starts at $W$ rather than at $S$, but its first application already yields $S$, so the two reach the same stable set.

## Sources

- R. Rendsvig, J. Symons and Y. Wang, *Epistemic logic*, Stanford Encyclopedia of Philosophy, substantive revision
  1 December 2023, §3.2 (common knowledge by the reflexive transitive closure of the union of the
  group's relations). <https://plato.stanford.edu/entries/logic-epistemic/>
- J. Bradfield and I. Walukiewicz, ["The mu-calculus and Model Checking"](https://doi.org/10.1007/978-3-319-10575-8_26),
  *Handbook of Model Checking*, Springer, 2018, [author manuscript](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf),
  §2.1, pp. 4–5 (greatest-fixed-point approximants on a finite model stabilize within the number of states).
