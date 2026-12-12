# Szykuła’s parameterized reset-word bound

Let $\mathcal A$ be a synchronizing complete deterministic finite automaton with $n$ states and no sink state (no state is fixed by every input letter). For $1\le i\le j\le n$, set

$$
D(j,i)=\sum_{s=i+1}^{j}\binom{n-s+2}{2}.
$$

For every integer $1\le k\le n/8$, put $h=\lfloor n/2\rfloor$. There exists a reset word of length at most

$$
\max\!\left\{\frac{k(3n^2-64k^2+144k+13)}{12},\ k(n-1)+D(n-k,h)\right\}+D(h,1).
$$

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

- [A short word removes a target state from the image of a subset or compresses that subset](short-word-avoids-or-compresses.md)
- [The Pin–Frankl bound for compressing a subset](pin-frankl-subset-compression.md)

## Expansion

The two intermediate results in Lemma 10 are the iterated avoidance-or-compression alternative (Lemma 3) and the word of rank at most $n/2$ under the short-avoidance hypothesis (Lemma 9, using Lemmas 7–8). Record both before treating the parameterized bound as ready.

## Sources

- M. Szykuła, [“Improving the Upper Bound on the Length of the Shortest Reset Words”](https://doi.org/10.4230/LIPIcs.STACS.2018.56), *STACS 2018*, LIPIcs 96, article 56, §1 (the sum denoted there by $C(j,i)$) and §3, Lemma 10, p. 56:8.
