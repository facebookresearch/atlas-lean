# Posterior expectation of the false discovery proportion

Let `μ` be a probability measure
(the posterior law of the unknown truth) and `H0 ω` the set of calls that are false discoveries,
with every event `{ω | i ∈ H0 ω}` measurable; no independence between calls is assumed. For every
call set `R`, the expected false discovery proportion `|R ∩ H0| / max |R| 1` equals
`(∑ i ∈ R, (1 - p i)) / |R|` with `p i = μ {ω | i ∉ H0 ω}` the posterior probability that call `i`
is a true discovery (both sides are `0` for `R = ∅`).

## Sources

- J. Köster, L. J. Dijkstra, T. Marschall, A. Schönhuth, *Varlociraptor: enhancing sensitivity and controlling false discovery rate in somatic indel discovery*, Genome Biology 21 (2020), 98, section "False discovery rate control" (the expected FDR of a call set annotated with posterior probabilities).
