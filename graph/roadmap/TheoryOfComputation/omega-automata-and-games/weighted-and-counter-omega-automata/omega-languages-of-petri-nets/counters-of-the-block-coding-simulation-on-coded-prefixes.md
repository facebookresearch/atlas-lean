# The counters of the block-coding simulation on coded prefixes

Let $\mathcal A$ be a [real-time Büchi one-counter automaton](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md) over a finite alphabet $\Sigma$ and let $\mathcal B_{\mathcal A}$ be its [block-coding simulation](block-coding-simulation-automaton.md), with $R$ and $n_i$ as on that page. Let $y \in R$ and $m \ge 1$ be such that $n_i = i$ for every $i \le m$. In every accepting run of $\mathcal B_{\mathcal A}$ on $y$, after the prefix of $y$ that ends with the separator following $x(m)$ has been read,

1. if $m$ is odd, then $C_3 = C_4 = 0$ and $C_1 + C_2 = m$;
2. if $m$ is even, then $C_1 = C_2 = 0$ and $C_3 + C_4 = m$.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [The block-coding simulation of a one-counter automaton by four blind counters](block-coding-simulation-automaton.md)

## Proof depends on

- [The block-coding simulation of a one-counter automaton by four blind counters](block-coding-simulation-automaton.md)

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088 (not read; unverified); read in arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers: §4, the claim on the counter values within the proof given for Lemma 4.2, with its proof by induction (pp. 255–256); the same counter values on the prefixes of a word of $R$ whose first blocks agree with those of the coding, within the proof given for Lemma 4.3 (p. 257).
