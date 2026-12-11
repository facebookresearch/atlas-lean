# Wait

For `u ∈ [0,1]`, let `S = {t | τ ≤ t ∧ u ≤ 1 - exp (-∫ s in τ..t, h s)}`.
The elapsed wait is `ENNReal.ofReal (sInf S - τ)` when `S` is nonempty, and `∞` otherwise.
It is zero at `u = 0` and infinite at `u = 1`, for any `h`. For a zero hazard every `u > 0`
has infinite wait. No division by the hazard or unique crossing is required.
