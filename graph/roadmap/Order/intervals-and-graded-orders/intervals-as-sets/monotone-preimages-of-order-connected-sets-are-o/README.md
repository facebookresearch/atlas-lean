# Monotone preimages of order-connected sets are order-connected

Let $f:P\to Q$ be a monotone function between preorders, meaning it preserves weak inequalities. Call a subset order-connected if it contains every point lying weakly between two of its elements. If $S\subseteq Q$ is order-connected, then $f^{-1}(S)=\{x\in P:f(x)\in S\}$ is order-connected. An empty preimage satisfies the condition vacuously.

## Idea

The image of a point between two endpoints cannot escape their image bounds, even if the map collapses them to a single value.

## Statements

- [Monotone preimages of order-connected sets are order-connected (`Set.OrdConnected.preimage_mono`)](monotone-preimages-of-order-connected-sets-are-o.md).
