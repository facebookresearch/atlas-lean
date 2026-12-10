# Serre's criterion for normality

**Serre's criterion for normality** (Stacks, Tag 031S, Lemma 10.157.4). Let `R` be a
Noetherian ring. Then every localization `R_p` of `R` at a prime is an integrally closed domain
(i.e. `R` is normal, Stacks Definition 10.37.11) if and only if `R` has

* `(R₁)`: for every prime `p` with `p.height ≤ 1`, `R_p` is a regular local ring
  (`IsRegularLocalRing`), and
* `(S₂)`: for every prime `p`, `min 2 (ringKrullDim R_p) ≤ IsLocalRing.depth R_p`, where `R_p` is
  regarded as a module over itself and the inequality is taken in `WithBot ℕ∞`.

Depth is Mathlib's `Ext`-based `IsLocalRing.depth`, which for the Noetherian local ring `R_p`
equals the supremum of the lengths of regular sequences in its maximal ideal
(`IsLocalRing.depth_eq_sSup_length_isRegular`), the definition used in the source. The
properties `(R₁)` and `(S₂)` are those of Tag 031P. No hypothesis of the printed statement is
dropped.
