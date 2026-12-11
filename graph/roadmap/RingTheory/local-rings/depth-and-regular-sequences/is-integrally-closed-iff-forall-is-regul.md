# Serre's criterion for normality, for Noetherian domains

**Serre's criterion for normality, for Noetherian domains** (Stacks, Tag 031S,
Lemma 10.157.4, for a domain). A Noetherian domain `R` is integrally closed if and only if it
has `(R₁)` (`R_p` is a regular local ring for every prime `p` with `p.height ≤ 1`) and `(S₂)`
(`min 2 (ringKrullDim R_p) ≤ IsLocalRing.depth R_p` for every prime `p`). The general form
for Noetherian rings, with normality (every `R_p` an integrally closed domain) in place of
`IsIntegrallyClosed R`, is `forall_isIntegrallyClosed_localization_iff`; together they show
that for a Noetherian domain `IsIntegrallyClosed R` is equivalent to normality in the sense of
Stacks.
