# Normalized matrix multiplicative weights iterate

On a nonempty finite index type,
form `W = exp (-η • ∑_{s < t} M s)` and return `(Re tr W)⁻¹ • W`. For Hermitian losses the
trace is positive real, so this is normalization by the trace. Rounds are zero-based; the sum
for `t = 0` is zero and for `t ≥ T` it contains all the losses. The definition is total even for
non-Hermitian inputs (the inverse of zero is zero). See Arora, Hazan and Kale, §5, Figure 4.
