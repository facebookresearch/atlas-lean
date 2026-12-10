# Intercept Displacement

Relative transverse displacement with initial state `(y₀, v₀)` at time `t₀`, constant target
acceleration `aT`, and interceptor acceleration command `u`, in integral form:
`y(t) = y₀ + v₀ (t - t₀) + (1 / 2) aT (t - t₀)² - ∫_{[t₀, t]} (t - τ) u(τ) dτ`.
For `t ≥ t₀` this is the integral form of `y'' = aT - u` with `y(t₀) = y₀` and `y'(t₀) = v₀`.
