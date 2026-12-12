# Freeness Problem

The *freeness problem* over a semigroup `S` whose elements have a computable
representation (modelled by `Encodable S`): the decision problem whose
instances are finite subsets `X ⊆ S` and whose question is whether `X` is a
code. `Free` is `Free[S]` and `FreeK k` is `Free(k)[S]`, its restriction to
`k`-element subsets (`k ≥ 1` in the source; the formalization admits `k = 0`
with the same defining equation). This is distinct from freeness of the generated
subsemigroup `X⁺`: `X⁺` is free iff some code `Y ⊆ X` satisfies `X ⊆ Y⁺`
(`free_closure_iff`).

## Sources

- Julien Cassaigne and Francois Nicolas, "On the decidability of semigroup freeness", RAIRO - Theoretical Informatics and Applications 46(3), 2012, pp. 355-399, doi:10.1051/ita/2012010; read in arXiv:0808.3112v4, Definition 1.7 and Remark 1.8.
