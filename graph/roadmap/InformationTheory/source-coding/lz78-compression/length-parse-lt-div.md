# LZ78 phrase-count bound

Let $A$ be a finite alphabet with $k$ letters and let $x$ be a
word over $A$ of length $n$ whose LZ78 parse has $c$ phrases. If
$(1 - \varepsilon_n) \log_k n > 0$ (hypothesis `hpos`), then

$$c < \frac{n}{(1 - \varepsilon_n) \log_k n},
\qquad \varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n}.$$

The hypothesis `hpos` forces $k \ge 2$ and, when $k \ge 2$, holds for all large $n$
(`DistinctParsing.eventually_one_sub_phraseCountEps_mul_logb_pos`).
