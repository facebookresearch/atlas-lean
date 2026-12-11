# Cascade

The XOR-masked cascade of a compression family H from b + s to b bits. Its key is one
compression key drawn by H's key generation and an independent uniform vector κ of ⌊log₂ t⌋ + 1
public b-bit masks. On the input (h₀, m₁, …, mₜ) it outputs hₜ, where hᵢ = H key ((hᵢ₋₁ ⊕ κ (ν₂ i))
‖ mᵢ) for 1 ≤ i ≤ t and ν₂ is the 2-adic valuation.
