# A Π₂ set that is not Δ₂

With the classes [$\Sigma_n$](is-sigma.md), [$\Pi_n$](is-pi.md) and [$\Delta_n$](is-delta.md) of the arithmetical hierarchy, there is a set $A \subseteq \mathbb{N}$ with
$A \in \Pi_2$ and $A \notin \Sigma_2$. In particular $A \notin \Delta_2$, and its complement is in $\Sigma_2$ but not in $\Pi_2$.

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [The arithmetical class $\Pi_n$](is-pi.md)
- [The class Δₙ of the arithmetical hierarchy](is-delta.md)

## Proof depends on

- [The arithmetical hierarchy is strict](../hierarchy-strict.md), at $n = 2$
- [The hierarchy is closed under computable precomposition](comp-closure.md)
- [The pairing function is computable](computable-pair.md)
- [The first projection of the pairing function is computable](computable-unpair-fst.md)
- [The second projection of the pairing function is computable](computable-unpair-snd.md)

## Expansion

A good expansion adds a page for one step: a set defined by an existential quantifier over a set of $\Sigma_n$, with $n \ge 1$, is in $\Sigma_n$. With it, a class $\Pi_2$
contained in $\Sigma_2$ would give $\Sigma_3 = \Sigma_2$, against the strictness of the hierarchy.

## Sources

- The result is derived here from the pages listed above.
