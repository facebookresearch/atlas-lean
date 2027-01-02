# High-temperature SK heat-bath Poincaré and gap bounds

Fix $0<\beta<1$. For each size $n$ use the [zero-field SK Gibbs model](gaussian-sk-heat-bath.md) with independent couplings of variance $\beta^2/n$, absorbing the inverse temperature into the couplings. Write $P_i f=\mathbb E_{\pi_W}(f\mid X_j,\ j\ne i)$ and $\mathcal E_W(f)=\sum_i\mathbb E_{\pi_W}(f-P_i f)^2$. There exists $C>0$ such that, with disorder probability tending to one, every real $f$ satisfies $\operatorname{Var}_{\pi_W} f\le C\mathcal E_W(f)$. With disorder probability tending to one the discrete gap of the [linked model](gaussian-sk-heat-bath.md), the spectral gap of its uniformly averaged single-site updates, is at least $1/(Cn)$ with the same $C$; [Rayleigh quotient for the discrete SK gap](gaussian-skheat-bath-discrete-gap-eq.md) writes this gap as the infimum, over positive-variance tests $f$, of the average over sites of the Gibbs-expected site conditional variance of $f$, divided by $\operatorname{Var}_{\pi_W} f$.

## Sources

- [Claimed statement: `SKHighTemperature.lean`, lines 70–72](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L70-L72)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/227.md)
- [Accompanying manuscript: A spectral gap throughout the high-temperature Sherrington–Kirkpatrick phase](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-spectral-gap-throughout-the-high-temperature-Sherrington-Kirkpatrick-phase-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
- [Pinned model and normalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L11-L62)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
