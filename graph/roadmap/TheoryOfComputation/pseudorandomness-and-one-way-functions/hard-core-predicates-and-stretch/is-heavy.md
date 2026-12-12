# Heavy codewords

An `n`-bit string `x` is heavy for `B` at accuracy `1 / m` when the
fraction of `r ∈ {0, 1} ^ n` with `B r = ⟨x, r⟩` is at least `1 / 2 + 1 / m`, where `⟨x, r⟩`
is the inner product modulo 2 (`xorDot`). For `m = 0`, the reciprocal term is taken to be zero, so
the agreement threshold is `1 / 2`.
