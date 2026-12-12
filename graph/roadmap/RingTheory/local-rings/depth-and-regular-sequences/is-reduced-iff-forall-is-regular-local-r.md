# Serre's criterion for reducedness

**Serre's criterion for reducedness** (Stacks, Tag 031R, Lemma 10.157.3). A Noetherian ring
`R` is reduced if and only if

* `(R₀)`: for every prime `p` of `R` with `p.height = 0`, the localization `R_p` is a regular
  local ring (`IsRegularLocalRing`), and
* `(S₁)`: for every prime `p` of `R`,
  `min 1 (ringKrullDim R_p) ≤ IsLocalRing.depth R_p`, where `R_p` is regarded as a module over
  itself and the inequality is taken in `WithBot ℕ∞`.

Depth is Mathlib's `Ext`-based `IsLocalRing.depth`; for the Noetherian local ring `R_p` it equals
the supremum of the lengths of `R_p`-regular sequences in its maximal ideal
(`IsLocalRing.depth_eq_sSup_length_isRegular`), which is the definition used in the source
(Tag 00LE). The properties `(R₀)` and `(S₁)` are those of Tag 031P. No hypothesis of the printed
statement is dropped.
