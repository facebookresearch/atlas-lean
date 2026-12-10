# `(R₁)` and `(S₂)` imply normality

**`(R₁)` and `(S₂)` imply normality** (Stacks, Tag 031S, Lemma 10.157.4, the implication
(2) ⇒ (1), in the form of its key step). Let `R` be a Noetherian ring such that

* `(R₁)`: for every prime `p` with `p.height ≤ 1`, `R_p` is a regular local ring, and
* `(S₂)`: for every prime `p`, `min 2 (ringKrullDim R_p) ≤ IsLocalRing.depth R_p`.

Then `R` is integrally closed in its total ring of fractions (`IsIntegrallyClosed R`, which
Mathlib defines through `FractionRing R`, the localization at all nonzerodivisors).

Proof: if `a / b` is integral with `b` a nonzerodivisor and `a ∉ b R`, take an associated prime
`P` of `R / b R` containing the annihilator of the class of `a`. Then `depth R_P ≤ 1`, so
`(S₂)` forces `height P ≤ 1`, and by `(R₁)` the ring `R_P` is regular of dimension `≤ 1`, hence
a field or a discrete valuation ring, so integrally closed; then `a ∈ b R_P`, contradicting the
choice of `P`.
