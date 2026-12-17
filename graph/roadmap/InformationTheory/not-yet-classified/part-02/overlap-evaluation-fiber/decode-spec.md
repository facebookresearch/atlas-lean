# Decoder specification for arbitrary erasure data

Let $T$ consist of the query nodes
where a partial field-valued table is present. A polynomial $f$ is returned precisely when
$|T|≥k$, its degree is below $k$, and its evaluations match every entry on $T$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409, give $(t-k)$-completeness and efficient implementation for two size-$t$ sets; this equivalence also tests consistency.
