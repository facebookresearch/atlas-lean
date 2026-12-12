# Subrepresentations and monoid-algebra submodules

Let $R$ be a commutative semiring, $G$ a monoid, and $V$ an $R$-module whose
addition is a commutative monoid. Let $\rho$ be an $R$-linear representation of $G$ on
$V$, so each $g\in G$ acts by an $R$-linear endomorphism $\rho(g)$, with the
identity and multiplication respected. Give $V$ its induced left module
structure over the monoid algebra $R[G]$: a finite sum $\sum_g a_g g$ acts as
$\sum_g a_g\rho(g)$.

The $R$-submodules of $V$ stable under every $\rho(g)$, ordered by inclusion,
are order-isomorphic to the $R[G]$-submodules of the induced module, also
ordered by inclusion. The correspondence keeps the underlying subsets in
both directions.

## Sources

- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Subrepresentation.subrepresentationSubmoduleOrderIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Subrepresentation.lean#L194).
