# Injectivity of the plane embedding on edges

For every $k \in \mathbb{N}$, the [plane embedding on edges](pcv-edge-embed.md) $\{x, y\} \mapsto \{\iota(x), \iota(y)\}$ is injective.

## Remarks

In general, if $\alpha$ and $\beta$ are types and $f \colon \alpha \to \beta$ is an injective function, then the induced map on unordered pairs $\{x, y\} \mapsto \{f(x), f(y)\}$ from the symmetric square of $\alpha$ to the symmetric square of $\beta$ is injective.

## Sources

- Mathlib, [`Sym2.map.injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sym/Sym2.lean#L274 "Sym2.map.injective"), for the remark.
