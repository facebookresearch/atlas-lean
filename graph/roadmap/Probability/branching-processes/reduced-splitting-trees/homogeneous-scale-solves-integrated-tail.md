# Homogeneous Scale solves Integrated Tail

For real constants `b,d,T`, the scale `W(t) = 1 + ∫₀ᵗ b exp((b−d)s) ds` is continuous
on `[0,T]`. Set `R(u) = b (W(u) − ∫₀ᵘ W(s) d exp(−d(u−s)) ds)`. Then `R` is
interval-integrable from `0` to `T`, and `W(t) = 1 + ∫₀ᵗ R(u) du` for every `0 ≤ t ≤ T`.
This includes `t = 0`, `t = T`, and `b = d`. The integral identity does not assert uniqueness.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, p. 6, Theorem 1, equations (3)–(4) (differential equation and constant rates; integrated here).
