# Boost Time

Primed time for an event `(t,x)` under the standard boost. Physical use requires
`|v| < c`. For `|v| ≥ c`, Physlib's `γ` evaluates to `0`, so this totalized formula returns `0`.

Its value is `boostTime c v t x = γ*(t - v*x/c²)`, where `c > 0` and
`γ = LorentzGroup.γ(v/c) = 1/Real.sqrt(1-v²/c²)`. The primed time is coordinate time.
