# Lt Ser

Least-significant-bit-first comparison of raw bit lists: `ltSer f p q` reads `p` and `q` from
their first bits, keeping in `f` whether the part read so far of `p` is below that of `q`; the
incoming `f` is the answer on a tie. On canonical encodings of `a` and `b` the answer is
`a < b ∨ (a = b ∧ f = true)` (`ltSer_encodeNat`). On other lists it compares bits, not numbers:
`ltSer false [] [false]` is `true` although both lists represent zero.
