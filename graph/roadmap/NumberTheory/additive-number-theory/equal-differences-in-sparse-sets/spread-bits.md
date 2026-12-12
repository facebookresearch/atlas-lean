# Spread Bits

`spreadBits n` moves the binary digits of `n` to the even places: `spreadBits n = ∑ᵢ nᵢ 4ⁱ`
where `n = ∑ᵢ nᵢ 2ⁱ` with `nᵢ ∈ {0, 1}`. It satisfies
`spreadBits n = n % 2 + 4 * spreadBits (n / 2)`, so `spreadBits 5 = 17` (`101₂ ↦ 10001₂`).
