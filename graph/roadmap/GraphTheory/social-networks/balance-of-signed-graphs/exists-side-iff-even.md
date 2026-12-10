# Balanced cycles

Let `σ : Sym2 V → Bool` be a signing and `c` a cycle of `G`. Some
assignment `side : V → Bool` satisfies `σ d.edge = (side d.fst ^^ side d.snd)` for every dart `d`
of `c` if and only if `c` has an even number of edges with `σ = true`.

## Sources

- F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953), 143–146, <https://doi.org/10.1307/mmj/1028989917>.
