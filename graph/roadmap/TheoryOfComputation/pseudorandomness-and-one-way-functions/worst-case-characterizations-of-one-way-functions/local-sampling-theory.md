# Local Sampling Theory

A record of the predicates `localSampler m t S` and `locallySamplable t D`, required to
satisfy these fields: `sampler_iff`, a family `S` is a local sampler exactly when one finite
random-access machine evaluates every output bit `S N r i` from the encoded pair `(N, i)` within
`t N` primitive steps with random access to the seed `r`; `distribution_iff`, a distribution family
is locally samplable exactly when it is the uniform-seed image of a local sampler; `read_bound`, a
successful evaluation within `t` steps reads at most `t` addresses; `read_locality`, a seed of the
same length agreeing at the read addresses gives the same bit and the same address transcript;
`uniform`, for some `C > 0` the identity sampler is a local sampler and the uniform distribution
is locally samplable within `C * (N.size + 1)` steps; and `keyed`, a keyed family with one such
`t N`-step evaluator is a local sampler and induces a locally samplable distribution under a
uniform key. These are requirements of the record, not proved results.
