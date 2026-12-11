# Verifies field iff

A candidate 16-bit field verifies against a list of 16-bit words iff its value plus the ordinary data sum is a nonzero
multiple of `0xFFFF`. Both zero representations verify for a nonzero data sum divisible by `0xFFFF`.
