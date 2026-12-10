# Normality implies `(R₁)` and `(S₂)`

**Normality implies `(R₁)` and `(S₂)`** (Stacks, Tag 031S, Lemma 10.157.4, (1) ⇒ (2)).
Let `R` be a Noetherian ring such that every localization `R_p` at a prime is an integrally
closed domain. Then

* `(R₁)`: `R_p` is a regular local ring for every prime `p` with `p.height ≤ 1`, and
* `(S₂)`: `min 2 (ringKrullDim R_p) ≤ IsLocalRing.depth R_p` for every prime `p` (with `R_p` a
  module over itself; the inequality is in `WithBot ℕ∞`).

The properties are those of Tag 031P, with "regular" meaning `IsRegularLocalRing`.
