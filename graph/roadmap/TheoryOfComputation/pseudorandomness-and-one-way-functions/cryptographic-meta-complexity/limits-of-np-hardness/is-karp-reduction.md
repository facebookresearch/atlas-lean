# The instance map of a Levin reduction is a Karp reduction

Let $(f, g, h)$ be a Levin
reduction from a relation $R_1 \subseteq \{0,1\}^* \times \{0,1\}^*$ to a relation
$R_2 \subseteq \{0,1\}^* \times \{0,1\}^*$. Then $f$ is a Karp reduction from $L(R_1)$ to $L(R_2)$,
where $L(R) = \{x : \exists w,\ (x, w) \in R\}$: $f$ is polynomial-time computable and, for every
bitstring $x$, $x \in L(R_1)$ if and only if $f(x) \in L(R_2)$.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Remark 8).
