# Qudit Pauli operators form a nice error basis

Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Then the `q ^ (2 n)` operators
`X(a) Z(b)` form a nice error basis: each is unitary, `X(0) Z(0) = I`,
`X(a) Z(b) X(a') Z(b') = ω ^ tr (b · a') X(a + a') Z(b + b')`, and `Tr (A^* B) = 0` for distinct
`A = X(a) Z(b)`, `B = X(a') Z(b')`; hence they are linearly independent and span all
`q ^ n × q ^ n` matrices. Unitarity is part of the source's definition of a nice error basis.

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2, Section II, the definitions of `X(a)` and `Z(b)`, Lemma 1 with eq. (1), Lemma 3 and Corollary 4.
