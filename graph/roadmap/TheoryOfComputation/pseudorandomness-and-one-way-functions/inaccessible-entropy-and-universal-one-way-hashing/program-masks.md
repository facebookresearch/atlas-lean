# Program Masks

The masks the reduction programs from the key, the target x = (h₀, m₁, …, mₜ), the guessed step
i (the one-based step j = i + 1) and a vector u of b-bit strings. Starting from κ = u, for each set
bit a of j in increasing order, with pivot p = ⌊j / 2^a⌋ · 2^a and start q = p - 2^a, it sets κ a =
h' ⊕ u a, where h' is the chaining value after steps q + 1, …, p - 1 (segment), started from h₀ if q
= 0 and from H key (u (ν₂ q) ‖ m_q) otherwise; masks at unset bits stay u. At a pivot the masked
chaining value is then u a; the intervening segment uses only masks at smaller valuations, which
have already been assigned.
