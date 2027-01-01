# Work-tape cells used by a configuration

Let $s\in\mathbb N$ and let $C$ be a [configuration](configuration.md) with $k$ work tapes.
It *uses at most $s$ cells* if one can choose a finite integer interval $I_i$ on each work
tape $i$ so that:

- $I_i$ contains cell $0$, the head position and every non-blank cell of tape $i$;
- $\sum_{i=0}^{k-1}|I_i|\le s$.

With no work tapes the sum is zero. Even a completely blank tape must include its cell $0$
in the count.
