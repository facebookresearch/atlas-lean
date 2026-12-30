# Lifting a family through a surjection

Let $q:X\to Y$ be a surjection and let $T$ be any index set. For every family $a:T\to Y$ there is a family $b:T\to X$ such that $q(b(t))=a(t)$ for all $t\in T$. Equivalently, the map from $X^T$ to $Y^T$ sending $b$ to $q\circ b$ is surjective.

## Sources

- Mathlib, [`Function.Surjective.comp_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Basic.lean#L611-L613).
