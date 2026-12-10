# Probability that a Bernoulli random subset keeps at least `q` points of a fixed set

Let
`u` be a finite set of a countable type, let `v` be any set, let `p ∈ [0, 1]` and let `q ∈ ℕ`. If
each point of `u` is kept independently with probability `p`, then at least `q` of the kept points
lie in `v` with probability the binomial upper tail

$$\operatorname{setBer}(u, p)\{T : \#(T \cap v) \ge q\} =
  \sum_{j = q}^{m} \binom{m}{j} p^j (1 - p)^{m - j}, \qquad m = \#(u \cap v),$$

an empty sum, equal to `0`, when `q > m`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3 and 2.5 (the counts `|G^a|` and `|S_i|`), https://doi.org/10.1093/bioinformatics/btae047.
