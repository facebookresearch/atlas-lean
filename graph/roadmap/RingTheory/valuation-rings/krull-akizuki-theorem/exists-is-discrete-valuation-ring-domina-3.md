# Discrete valuation rings dominating a Noetherian local domain

Let `R` be a Noetherian local
ring which is not a field, `K` its fraction field (so `R` is a domain, as `IsFractionRing R K`
embeds it in `K`) and `L` a finitely generated field extension of `K`, stated as
`Algebra.EssFiniteType K L` (equivalent to `⊤ : IntermediateField K L` being
finitely generated, by `IntermediateField.fg_top_iff`). Then there is a valuation subring `V` of
`L` (whose fraction field is `L`) which is a discrete valuation ring and dominates `R`: it
contains the image of `R`, and the image of the maximal ideal of `R` consists of nonunits of `V`.

This is the Stacks project, Lemma 10.119.13 (Tag 00PH): "Let `R` be a Noetherian local domain
with fraction field `K`. Assume that `R` is not a field. Let `L/K` be a finitely generated field
extension. Then there exists discrete valuation ring `A` with fraction field `L` which dominates
`R`."
