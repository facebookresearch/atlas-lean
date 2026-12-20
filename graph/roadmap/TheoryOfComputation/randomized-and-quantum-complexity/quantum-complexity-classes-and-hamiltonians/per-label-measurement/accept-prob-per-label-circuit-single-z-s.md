# Accept Prob per Label Circuit single z String

Accept-iff-`σ · parity = -1` on computational-basis inputs, for
`Z`-strings. Let every address `addr i` be below `N` (the addresses need not
be injective), and let the ancilla satisfy `0 < anc < N` and `addr i ≠ anc`
for every `i`. For a basis state `s` whose ancilla bit is `0`, the circuit
for the label `(0, b)` accepts `s` with probability `1` when
`σ · (-1) ^ (b · localBits addr s) = -1` and `0` otherwise, where `σ = -1`
when `neg` holds and `σ = 1` otherwise.
