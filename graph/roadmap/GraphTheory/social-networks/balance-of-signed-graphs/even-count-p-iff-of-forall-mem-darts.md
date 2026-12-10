# Parity of negative edges along an induced walk

Let `σ : Sym2 V → Bool` be a signing and
`side : V → Bool`. For every walk `p` from `u` to `v` such that
`σ d.edge = (side d.fst ^^ side d.snd)` for every dart `d` of `p`, the number of edges of `p`
with `σ = true`, counted with multiplicity, is even if and only if `side u = side v`.

## Sources

- F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953), 143–146, <https://doi.org/10.1307/mmj/1028989917>.
