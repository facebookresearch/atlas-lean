# Compact valuation balls in a local field

Let $K$ be a field with a valuative relation (an equivalence class of valuations), and let $v\colon K\to\Gamma_0$ be its canonical valuation into its value group with zero $\Gamma_0$. Assume $v$ is nontrivial (some nonzero $x$ has $v(x)\ne1$), $K$ carries the topology defined by $v$, and $K$ is locally compact. Then for every $\gamma\in\Gamma_0$ the set $\{x\in K:v(x)\le\gamma\}$ is compact.

## Idea

A compact neighbourhood of zero contains a closed valuation ball of nonzero radius. That ball is compact as a closed subset of the neighbourhood. Scaling by a suitable nonzero field element carries it homeomorphically onto any ball about zero of nonzero radius; the radius-zero ball is just $\{0\}$.

## Statements

- [Closed balls around zero are compact](closed-balls-around-zero-are-compact.md) — `IsNonarchimedeanLocalField.isCompact_closedBall`.

## In Mathlib

- [`instIsNonarchimedeanLocalFieldPadic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/LocalField.lean#L28 "instIsNonarchimedeanLocalFieldPadic") — the local-field structure of the p-adic rationals.
- [`PadicInt.totallyBounded_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/ProperSpace.lean#L48 "PadicInt.totallyBounded_univ") — finite covers at each scale for the p-adic integer ball.
