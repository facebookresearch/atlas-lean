# An existential quantifier over a Σₙ set stays in Σₙ

Let $n\ge1$ and let $B\subseteq\mathbb N$ be in [$\Sigma_n$](is-sigma.md). Then the set

$$
A=\{x\in\mathbb N:\ \langle x,y\rangle\in B\text{ for some }y\in\mathbb N\}
$$

is in $\Sigma_n$, where $\langle\cdot,\cdot\rangle$ is the pairing bijection of the definition. For $n=0$ the statement fails in general: by [the strictness of the hierarchy](../hierarchy-strict.md) some $\Sigma_1$ set is not computable, and it is the projection of its computable $\Pi_0$ matrix.

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md): the classes $\Sigma_n$ and the pairing bijection.

## Proof depends on

- [The arithmetical class $\Pi_n$](is-pi.md): the class $\Pi_{n-1}$ of the matrix.
- [The pairing function is computable](computable-pair.md): the pairing function is computable.
- [The first projection of the pairing function is computable](computable-unpair-fst.md): its first projection is computable.
- [The second projection of the pairing function is computable](computable-unpair-snd.md): its second projection is computable.
- [Computable functions are closed under composition](../../computability/computable-functions-are-closed-under-composition.md): composites of computable functions are computable.
- Applying a computable function of two arguments to two computable components gives a computable function (Mathlib, `Computable₂.comp`), for $u\mapsto\langle\langle p_1u,p_1p_2u\rangle,p_2p_2u\rangle$.
- [The hierarchy is closed under computable precomposition](comp-closure.md): a $\Pi_{n-1}$ set stays in $\Pi_{n-1}$ under precomposition with a computable function.
- The pairing is a bijection: each $w$ is $\langle u,v\rangle$ for exactly one pair, namely its two projections (Mathlib, `Nat.pair_unpair`, `Nat.unpair_pair`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
