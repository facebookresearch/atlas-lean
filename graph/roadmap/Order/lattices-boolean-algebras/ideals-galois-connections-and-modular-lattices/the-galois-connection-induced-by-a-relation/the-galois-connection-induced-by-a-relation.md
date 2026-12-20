# The Galois connection induced by a relation

Let $R$ be a relation from a type $X$ to a type $Y$. For $S\subseteq X$, let $L(S)$ consist of all $y\in Y$ related to every member of $S$. For $T\subseteq Y$, let $U(T)$ consist of all $x\in X$ related to every member of $T$, with $x$ always the first argument of $R$. Ordering subsets of $X$ by inclusion and subsets of $Y$ by reverse inclusion, the maps form a Galois connection: $T\subseteq L(S)$ if and only if $S\subseteq U(T)$. Universal conditions over empty subsets are vacuous.

## Sources

- Mathlib, [`SetRel.gc_leftDual_rightDual`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Rel/GaloisConnection.lean#L56 "SetRel.gc_leftDual_rightDual").
