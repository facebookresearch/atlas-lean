# Monotone preimages of order-connected sets are order-connected

Let $f:P\to Q$ be a monotone function between preorders, meaning it preserves weak inequalities. Call a subset order-connected if it contains every point lying weakly between two of its elements. If $S\subseteq Q$ is order-connected, then $f^{-1}(S)=\{x\in P:f(x)\in S\}$ is order-connected. An empty preimage satisfies the condition vacuously.

## Sources

- Mathlib, [`Set.OrdConnected.preimage_mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/OrdConnected.lean#L58 "Set.OrdConnected.preimage_mono").
