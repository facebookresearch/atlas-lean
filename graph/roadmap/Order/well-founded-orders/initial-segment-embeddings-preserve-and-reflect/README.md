# Initial segment embeddings preserve and reflect covers

Let $f$ be an initial segment embedding between partial orders, for their strict comparisons. For any $a,b$ in its source, $f(b)$ covers $f(a)$ if and only if $b$ covers $a$. On the source side this means $a<b$ and no source element $c$ satisfies $a<c<b$. On the target side it means $f(a)<f(b)$ and no target element $y$ satisfies $f(a)<y<f(b)$.

## Idea

The range being downward closed ensures that a potential intermediate point below $f(b)$ cannot be missed by the embedding.

## Statements

- [Initial segment embeddings preserve and reflect covers (`InitialSeg.apply_covBy_apply_iff`)](initial-segment-embeddings-preserve-and-reflect.md).
