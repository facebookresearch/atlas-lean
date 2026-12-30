# Words outside the coding that the block-coding simulation accepts

Let $\mathcal A$ be a [real-time Büchi one-counter automaton](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md) over a finite alphabet $\Sigma$, let $\mathcal B_{\mathcal A}$ be its [block-coding simulation](block-coding-simulation-automaton.md) and let $h$ be the [block coding](coding-of-words-by-blocks-of-zeros.md). Let $y \in L(\mathcal B_{\mathcal A})$ with $y \notin h(\Sigma^\omega)$; then $y \in R$, say $y = A\,0^{n_1}x(1)\,B\,0^{n_2}x(2)\,A \cdots$ as on the page of the simulation, and some $i$ has $n_i \ne i$. If $i_0$ is the least such $i$, then $i_0 = 1$ or $n_{i_0} < i_0$.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [The block-coding simulation of a one-counter automaton by four blind counters](block-coding-simulation-automaton.md)
- [The coding of infinite words by blocks of zeros](coding-of-words-by-blocks-of-zeros.md)

## Proof depends on

- [The block-coding simulation of a one-counter automaton by four blind counters](block-coding-simulation-automaton.md)
- [The counters of the block-coding simulation on coded prefixes](counters-of-the-block-coding-simulation-on-coded-prefixes.md)

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088 (not read; unverified); read in arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers: §4, Lemma 4.3 and its proof (pp. 256–257).
