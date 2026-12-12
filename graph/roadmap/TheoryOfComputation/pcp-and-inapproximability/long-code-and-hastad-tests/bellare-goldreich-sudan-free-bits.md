# Bellare–Goldreich–Sudan: free bits, the long code and nonapproximability

Bellare, Goldreich and Sudan built PCPs for NP with amortized free-bit complexity 2 plus epsilon using the long code, yielding hardness of approximating clique within N to the 1/3 minus epsilon and chromatic number within N to the 1/5 minus epsilon.

**Theorem (Bellare–Goldreich–Sudan, 1998).** Consider PCP verifiers with perfect completeness and soundness error $s(n)$, where $0 < s(n) < 1$. For a random string $R$, call an answer pattern accepting if the verifier accepts it: for nonadaptive verifiers, an assignment of bits to the positions queried on $R$; for adaptive ones, a full transcript of answers. The free-bit complexity $f(n)$ is the maximum over random strings $R$ of $\log_2 \max\{1, a(R)\}$, where $a(R)$ is the number of accepting answer patterns on $R$ (a random string with no accepting pattern counts as one), and the amortized free-bit complexity is $\bar f = \limsup_n f(n)/\log_2(1/s(n))$. Bellare, Goldreich and Sudan prove: for every $\varepsilon > 0$, every language in $\mathrm{NP}$ has a PCP verifier with $O(\log n)$ random bits, perfect completeness, soundness bounded away from one, and amortized free-bit complexity at most $2 + \varepsilon$. Consequently, for every $0 < \varepsilon < 1/3$, no polynomial-time algorithm approximates the maximum clique of $N$-vertex graphs within a factor $N^{1/3 - \varepsilon}$ unless $\mathrm{NP} = \mathrm{coRP}$, and for every $0 < \varepsilon < 1/5$ none approximates the chromatic number within $N^{1/5 - \varepsilon}$ unless $\mathrm{NP} = \mathrm{ZPP}$.

## Expansion

The verifier composes a two-prover outer system obtained from the PCP theorem and parallel repetition with inner verifiers that check folded long codes, the truth tables of dictators $g \mapsto g(a)$ over Boolean functions $g$ on the label set, by tests with few accepting patterns; soundness is analyzed by Fourier analysis of the long code.

FGLSS graph: for a verifier with randomness $r$ and free-bit complexity $f$ on input $x$, take a vertex $(R, \sigma)$ for every random string $R$ and every accepting pattern $\sigma$ on $R$, and join two vertices $(R, \sigma)$ and $(R', \sigma')$ with $R \ne R'$ when $\sigma$ and $\sigma'$ agree on every position queried by both (vertices with the same $R$ are never adjacent). There are $\sum_R a(R) \le 2^{r + f}$ vertices, at most, with equality only when every random string has $2^f$ accepting patterns. A clique picks at most one consistent pattern per random string and so corresponds to a partial proof; hence the clique number is $2^r$ times the maximum acceptance probability: $2^r$ on yes-instances and at most $s \cdot 2^r$ on no-instances. Amplifying the gap by randomized graph products (sequential repetition with random walks or random sampling of random strings), together with padding to equalize vertex counts, turns amortized free-bit complexity $\bar f$ into clique hardness $N^{1/(1 + \bar f) - \varepsilon}$; the randomized reductions account for the $\mathrm{coRP}$ assumption. A separate randomized reduction from clique to chromatic number, with its own rounding of parameters, gives the coloring bound under $\mathrm{NP} \ne \mathrm{ZPP}$.

Key unstated prerequisites needed before this node is ready for formalization:

- PCP verifiers with nonadaptive or adaptive queries, free bits and the soundness range $0 < s < 1$.
- The FGLSS graph with per-random-string consistency, and its clique number.
- Folded long codes and their Fourier analysis.
- Randomized graph products for gap amplification and the clique-to-coloring reduction.

## Depends on

- [Long code and folded tables](long-code-and-folded-tables.md)

## Proof depends on

- [Long code and folded tables](long-code-and-folded-tables.md)

## Sources

- M. Bellare, O. Goldreich and M. Sudan, "Free bits, PCPs, and nonapproximability—towards tight results", SIAM Journal on Computing 27(3) (1998), 804–915, [doi:10.1137/S0097539796302531](https://doi.org/10.1137/S0097539796302531) (definitions of free-bit and amortized free-bit complexity, the PCP construction with amortized free-bit complexity $2 + \varepsilon$, and the clique and chromatic number consequences, stated in the introduction).
