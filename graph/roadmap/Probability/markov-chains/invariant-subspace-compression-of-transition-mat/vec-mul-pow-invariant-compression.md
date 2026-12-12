# Vec Mul pow invariant Compression

Let `P`, `D`, and `χ` be finite real matrices with `D` positive definite, `χ` of full
column rank (injective `mulVec`), and `P * χ = χ * Λ`. For any row vector `ρ` and any natural
number `t`, propagating by `P ^ t` and then multiplying by `χ` gives the same row vector as
multiplying by `χ` first and then propagating by the `t`-th power of the weighted compression.
