# The jump rates of the population process

From an active population `A` of size `n`, the
chain jumps to `B` at the rate `holdRate Λ A * jumpPMF Λ A B`, which is the sum of the rates
`Λ n j` of the events `(u, j)`, with `u ∈ A`, such that `replace A u j = B`.
