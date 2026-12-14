# Segment

Starting after step `start` from the chaining value `h`, evaluate `len` consecutive compression
steps: step i, for start < i ≤ start + len, maps the chaining value hᵢ₋₁ to H key ((hᵢ₋₁ ⊕ maskAt κ
(ν₂ i)) ‖ mᵢ), where mᵢ is the i-th block of x (all zeros when i > t) and ν₂ is the 2-adic
valuation.
