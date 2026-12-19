# Chains of adjacent list entries

For a relation $R$, a list with head $a$ and tail $l$ is an $R$-chain exactly when $l$ is empty, or $l$ has a head $b$ with $R(a,b)$ and is itself an $R$-chain.

## Idea

Adjacency, not all-pairs comparison, is the test: after checking the first edge, only the tail remains.

## Statements

- [Chains of adjacent list entries (`List.isChain_cons_iff`)](chains-of-adjacent-list-entries.md).
