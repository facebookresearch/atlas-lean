# Lemma 11 for value laws

Let bidders `0, …, n` have independent values with probability
laws `μ i`. Let the special buyer `0` have left CDF `Pr[V₀ < p] = p / (p + r₀)` for `p > 0`, with
`r₀ ≥ 0`, and let the ordinary buyers have laws on `[0, ∞)` with raw revenue curves `rᵢ` concave
on `(0, 1]`, with right limits `rᵢ(0+)` at `0`. For each ordinary buyer with `rᵢ(0+) > 0`, assume
the chord version of Lemma 6: some `u ∈ (0, 1]` satisfies `(rᵢ(u) - rᵢ(0+))/u > 1 + r₀`. Let
`β > 1` be a real price at which
* the expected receipt `AP(β)` of the anonymous price `β` (ties buy) is `1`;
* every ordinary buyer with `Pr[Vᵢ < β] < 1` has `Pr[Vᵢ < p] = 1 - bᵢ/(p - aᵢ)` for all `p > β`,
  for some `aᵢ > 1` and `bᵢ ≥ 0`;
* the expected receipt `p ↦ AP(p)` has right derivative `0` at `β` (within `[β, ∞)`).

Then `1/√3 < r₀`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 11 and Appendix C.4. The source assumes a critical instance of Program (P0) (Definition 2), which is also feasible with `β` the largest price where `AP = 1`; neither is assumed here. Lemma 6 is in chord form and regularity is concavity of the raw curve on `(0, 1]`; the hypotheses are not identified with the source's.
