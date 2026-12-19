# Chains of adjacent list entries

For a binary relation $R$, a list is an $R$-chain when $R(x,y)$ holds for every two adjacent entries $x,y$, in that order. The empty list is an $R$-chain. A list with head $a$ and tail $l$ is an $R$-chain exactly when $l$ is empty, or $l$ is itself an $R$-chain with first entry $b$ satisfying $R(a,b)$.

## Idea

Adjacency, not all-pairs comparison, is the test: after checking the first edge, only the tail remains.

## Statements

- [Chains of adjacent list entries (`List.isChain_cons_iff`)](chains-of-adjacent-list-entries.md).
