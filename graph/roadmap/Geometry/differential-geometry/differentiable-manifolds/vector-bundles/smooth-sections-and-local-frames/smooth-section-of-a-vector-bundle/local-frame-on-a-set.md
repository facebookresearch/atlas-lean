# Cⁿ local frame on a set

Let $k$ be a nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$, $M$ a charted space with model $I$, $F$ a normed $k$-space, and $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $V\to M$ be a fibre bundle with model fibre $F$ whose fibres are $k$-vector spaces. A family $(s_i)_{i\in\iota}$ of sections of $V$, indexed by an arbitrary type $\iota$, is a $C^n$ local frame on a set $U\subseteq M$ if three conditions hold:

- for each $x\in U$, the vectors $(s_i(x))_{i\in\iota}$ are linearly independent over $k$ in $V_x$;
- for each $x\in U$, these vectors span $V_x$ over $k$;
- for each $i$, the map $x\mapsto(x,s_i(x))$ into the total space is $C^n$ on $U$.

No vector-bundle, finite-rank or openness assumption is made, and the sections are unconstrained outside $U$.

## Sources

- Mathlib, [`IsLocalFrameOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/LocalFrame.lean#L128 "IsLocalFrameOn").
