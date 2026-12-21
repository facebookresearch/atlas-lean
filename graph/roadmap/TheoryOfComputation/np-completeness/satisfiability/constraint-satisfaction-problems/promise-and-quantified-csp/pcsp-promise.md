# Pcsp Promise

For templates `A` and `B`, a bitstring `x` lies in the promise of `PCSP(A, B)` when the
`CSP(A)` decision problem accepts it (it encodes a well-formed structure over the signature of
`A` that maps homomorphically to `A`) or the `CSP(B)` decision problem rejects it (undecodable
and malformed bitstrings included, following the convention of `cspDec`).
