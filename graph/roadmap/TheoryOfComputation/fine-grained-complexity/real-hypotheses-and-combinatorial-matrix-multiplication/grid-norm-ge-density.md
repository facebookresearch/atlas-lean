# A Boolean matrix's grid norm is at least its density

For nonempty finite
index types `X` and `Y`, a Boolean matrix `B`, and integers `k, l ≥ 1`, let
`A x y = if B x y then 1 else 0`. The norm `gridNorm A k l` is
`(𝔼_{x₁,…,xₖ} 𝔼_{y₁,…,yₗ} ∏ᵢ ∏ⱼ A(xᵢ,yⱼ))^(1/(k*l))`, where all tuples,
including repeated indices, are averaged uniformly. It is at least
`δ = density B = 𝔼[A]`. The imported predicate `IsGridRegular A k l ε` means
`gridNorm A k l ≤ (1 + ε) * δ`.

Nonemptiness is explicit so the uniform averages have nonzero denominators.

## Sources

- Zander Kelley, Shachar Lovett and Raghu Meka, "Explicit separations between randomized and deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451; Amir Abboud, Nick Fischer, Zander Kelley, Shachar Lovett and Raghu Meka, "New Graph Decompositions and Combinatorial Boolean Matrix Multiplication Algorithms", STOC (2024), arXiv:2311.09095; Zander Kelley and Raghu Meka, "Strong Bounds for 3-Progressions", FOCS (2023), arXiv:2302.05537.
