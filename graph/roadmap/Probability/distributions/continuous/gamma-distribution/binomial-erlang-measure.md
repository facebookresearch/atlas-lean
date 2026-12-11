# Binomial–Erlang mixture

For `z ∈ ℕ`, a success probability `p` and a rate `r`, the
mixture `∑_{k=0}^{z} C(z, k) p^k (1 - p)^{z-k} · erlangMeasure k r` of Erlang laws with binomial
weights. Each weight enters through `ENNReal.ofReal`, so a negative weight counts as `0`.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, Materials and methods, Theorem 3 (`W` is a sum of `K` independent exponential variables with parameter `λ/α`, where `K` is binomial with `z` trials and success probability `λ/α`).
