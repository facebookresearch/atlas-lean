# The Galois connection induced by a relation

Let $R$ be a relation from a type $X$ to a type $Y$. For $S\subseteq X$, let $L(S)$ consist of all $y\in Y$ related to every member of $S$. For $T\subseteq Y$, let $U(T)$ consist of all $x\in X$ related to every member of $T$, with $x$ always the first argument of $R$. Ordering subsets of $X$ by inclusion and subsets of $Y$ by reverse inclusion, the maps form a Galois connection: $T\subseteq L(S)$ if and only if $S\subseteq U(T)$. Universal conditions over empty subsets are vacuous.

## Idea

Both sides test whether every pair in the same rectangle satisfies the relation; they differ only in whether one examines the rows or the columns first.

## Statements

- [The Galois connection induced by a relation (`SetRel.gc_leftDual_rightDual`)](the-galois-connection-induced-by-a-relation.md).
