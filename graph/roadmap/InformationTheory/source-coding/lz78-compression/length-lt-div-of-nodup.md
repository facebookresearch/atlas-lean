# Distinct-phrase counting lemma

Let $A$ be a finite alphabet with $k$ letters and let
`ws` be a list of $c$ pairwise distinct words over $A$ (hypothesis `hws`) of total length $n$,
for instance a parsing of a word of length $n$ into distinct phrases. If
$(1 - \varepsilon_n) \log_k n > 0$ (hypothesis `hpos`), then

$$c < \frac{n}{(1 - \varepsilon_n) \log_k n},
\qquad \varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n}.$$

The hypothesis `hpos` forces $k \ge 2$ and, when $k \ge 2$, holds for all large $n$
(`eventually_one_sub_phraseCountEps_mul_logb_pos`).
