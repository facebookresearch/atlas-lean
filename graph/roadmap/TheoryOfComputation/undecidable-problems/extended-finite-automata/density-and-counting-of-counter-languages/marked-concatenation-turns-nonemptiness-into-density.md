# Marked concatenation turns nonemptiness into density

Let $\Sigma$ be a finite alphabet, $\natural\notin\Sigma$ a letter, $\Delta=\Sigma\cup\{\natural\}$ and $L\subseteq\Sigma^*$. Put

$$
L'=L\,\natural\,\Delta^* .
$$

1. $L'$ is [dense](prefix-suffix-and-infix-dense-languages.md) as a language over $\Delta$ if and only if $L\ne\emptyset$.
2. If $L=L(M)$ for a machine $M$ in $2\mathrm{DCM}(k)$, a [two-way deterministic finite automaton](../checking-stack-automata-with-counters/two-dcm.md) with end-markers on both sides of the input and $k$ reversal-bounded counters, then $L'=L(M')$ for a machine $M'$ in $2\mathrm{DCM}(k)$ that can be computed from $M$.

## Depends on

- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Two DCM](../checking-stack-automata-with-counters/two-dcm.md) and [Checking stack automata with reversal-bounded counters](../checking-stack-automata-with-counters/checking-stack-automata-with-reversal-bounded.md), for two-way deterministic counter machines and the bound on reversals

## Expansion

Compare the first assertion with the cited proposition, which is stated for families of languages with undecidable emptiness. The proof uses only the definitions.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; in the numbering of arXiv:1903.03018v1, Proposition 7 (not read; unverified), for the use of marked concatenation.
- Both assertions in this form are derived here.
