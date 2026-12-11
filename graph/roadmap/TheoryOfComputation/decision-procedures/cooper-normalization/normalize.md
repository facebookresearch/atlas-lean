# Normalize

Normalize one literal for the modulus `m`: apply `toMult m` and then
`substMult m`, both by integer quotients. A literal without `x` is unchanged. When
the coefficient `k` of `x` is nonzero and `m` is positive and divisible by `|k|`,
the scaled coefficient is `±m`, so the result has coefficient `±1` and holds at
`m * x` exactly when the literal holds at `x`; neither fact is proved here. For any
other `m` neither need hold.
