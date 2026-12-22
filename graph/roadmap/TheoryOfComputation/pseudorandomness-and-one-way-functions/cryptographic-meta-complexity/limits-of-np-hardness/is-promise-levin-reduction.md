# Levin reductions between promise problems

Let $(R^1_Y, R^1_N)$ and $(R^2_Y, R^2_N)$ be
pairs of relations on bitstrings with $R^1_Y \subseteq R^1_N$ and $R^2_Y \subseteq R^2_N$. A triple
$(f, g, h)$ of functions $f : \{0,1\}^* \to \{0,1\}^*$ and
$g, h : \{0,1\}^* \times \{0,1\}^* \to \{0,1\}^*$ is a Levin reduction from $(R^1_Y, R^1_N)$ to
$(R^2_Y, R^2_N)$ when $f$, $g$ and $h$ are polynomial-time computable and
* for every $(x, w) \in R^1_Y$, $(f(x), g(x, w)) \in R^2_Y$, and
* for all bitstrings $x$ and $w$, if $(f(x), w) \in R^2_N$ then $(x, h(x, w)) \in R^1_N$.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definition 9).
