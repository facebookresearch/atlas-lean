# Alphabet matrix saturation

OpenAI's unrefereed formal development defines this notion as follows. Write $[k]=\{0,\ldots,k-1\}$, with $[0]=\varnothing$. For natural numbers $H,m,s$, the columns are *all* words of length $m$ on the alphabet $[H]$. A matrix is a function $A:[s]\times[H]^m\to[H]$.

The matrix is **saturated** if, for every set $T\subseteq[H]^m$ of exactly $m+1$ distinct columns, there is a row $r\in[s]$ such that

$$
\{A(r,z):z\in T\}=[H].
$$

The row may depend on $T$, but the same row must display every symbol; one cannot choose a different row for each symbol.

## Sources

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
