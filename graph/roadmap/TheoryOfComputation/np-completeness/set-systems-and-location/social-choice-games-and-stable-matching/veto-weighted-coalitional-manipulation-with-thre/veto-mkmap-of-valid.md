# The map on well-formed instances, up to decoding

For every bit string `x` and all
`S`, `ws`, `p` with `bitDecode x = some (S, ws, p)`, every ranking of `S` a permutation of
`[0, 1, 2]` and `p < 3`, the output `vetoMKMap x` decodes to the MULTIPLE KNAPSACK instance with
items `(w, 1)` for `w ∈ ws` in order, then `(v + 1 + M, 1)` and `(v + 1 + 2M, 1)`; capacities
`W + e₂ + M` and `W + e₁ + 2M`; and target `n + 2`. Here `W` and `n` are the sum and length of
`ws`, `M = W + e₁ + e₂ + 1`, `V c` is the total weight of the votes of `S` whose ranking ends
in `c`, `v = V p`, and `e₁`, `e₂` are `V` of the lower and of the higher of the two other
candidates. The guarantee is about the decoded value: the output copies the manipulator weight
payloads of `x` bit for bit, so it need not be the canonical bytes of that instance.
