# Resolution modularity

For a labeling `c`, `Q = (∑ eᵢⱼ) / M`, the sum over the ordered
pairs `(i, j)` with `cᵢ = cⱼ` of the excess weights `eᵢⱼ = wᵢⱼ − γ dᵢ dⱼ / M`, where `dᵢ` is the
row sum of `i` and `M = ∑ᵢ dᵢ > 0`.

Source form: with adjacency `A`, degrees `k` and `2m = ∑ᵢⱼ Aᵢⱼ` (here `M`), the resolution
modularity of Reichardt and Bornholdt is `Q = (1/2m) ∑ᵢⱼ (Aᵢⱼ − γ kᵢ kⱼ / 2m) δ(cᵢ, cⱼ)`, and
`γ = 1` gives the modularity of Newman and Girvan (J. Reichardt and S. Bornholdt, Phys. Rev. E 74
(2006) 016110; M. E. J. Newman and M. Girvan, Phys. Rev. E 69 (2004) 026113). Luecken and Theis
(Mol. Syst. Biol. 15 (2019) e8746, Clustering) apply it to single-cell neighbourhood graphs.
