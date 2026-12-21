# The number of a string over the indices 1 to N

Let $N \ge 1$. The number $[w] \in \mathbb N$ of a finite string $w$ over the alphabet $\{1, \ldots, N\}$ is defined by recursion on the length of $w$: the empty string $\epsilon$ has $[\epsilon] = 0$, and a nonempty string $i_0 i_1 \cdots i_k$, with $k \ge 0$ and $i_0, \ldots, i_k \in \{1, \ldots, N\}$, has

$$
[i_0 i_1 \cdots i_k] = N \cdot [i_1 \cdots i_k] + i_0, \qquad \text{so that} \qquad [i_0 i_1 \cdots i_k] = i_0 + i_1 \cdot N + \cdots + i_k \cdot N^k.
$$

A natural number $n$ *represents* the string $w$ when $n = [w]$.

## Remarks

The source gives this numbering of the candidate strings in the proof of its Theorem 1, with a worked example for $N = 3$ in which $102$ encodes the string $3313$ and the string $112$ is sent to $22$ (p. 301).

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 301.
