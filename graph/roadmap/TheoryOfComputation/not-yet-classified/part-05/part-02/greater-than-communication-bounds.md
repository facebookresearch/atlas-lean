# Randomized and deterministic communication for unsigned comparison

For $n\ge 1$,
let the parties hold $n$-bit integers $a,b$. Deterministic communication for deciding $a\ge b$
costs exactly $n+1$ bits. For every real error tolerance $\varepsilon>0$, a public-coin protocol
has error at most $\varepsilon$ on each input pair and worst-case cost at most
$144(\lceil\log_2(n+1)\rceil+k+1)+2$ bits, where $k$ is the least nonnegative integer with
$2^k\ge 1/\varepsilon$. In particular, inverse-polynomial error costs logarithmic communication.

## Sources

- N. Nisan, *The communication complexity of threshold gates*, in *Combinatorics, Paul Erdős is Eighty*, Vol. 1 (1993), §3.1, Theorem 1a (the comparison protocol in its proof), read in the author-hosted version <https://www.cs.huji.ac.il/~noam/publications/cc-thrshold.pdf>; the displayed constants and the deterministic equality are proved here.
