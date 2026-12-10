# Pcsp Validate

For a target `B`, the validator accepts a pair `(x, w)` exactly when `x` decodes to a
well-formed structure `X` over the signature of `B` and the table `w` witnesses a homomorphism
`X → B` (in the sense of `pcspWitness`); it rejects every other pair.
