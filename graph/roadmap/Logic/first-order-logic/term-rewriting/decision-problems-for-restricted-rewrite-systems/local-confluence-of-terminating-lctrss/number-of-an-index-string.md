# The number of a string over the indices 1 to N

Let $N \ge 1$. The number $[w] \in \mathbb N$ of a finite string $w$ over the alphabet $\{1, \ldots, N\}$ is defined by recursion on the length of $w$: the empty string $\epsilon$ has $[\epsilon] = 0$, and a nonempty string $i_0 i_1 \cdots i_k$, with $k \ge 0$ and $i_0, \ldots, i_k \in \{1, \ldots, N\}$, has

$$
[i_0 i_1 \cdots i_k] = N \cdot [i_1 \cdots i_k] + i_0, \qquad \text{so that} \qquad [i_0 i_1 \cdots i_k] = i_0 + i_1 \cdot N + \cdots + i_k \cdot N^k.
$$

A natural number $n$ *represents* the string $w$ when $n = [w]$.

## Remarks

The source defines: "We encode candidate strings over $\{1, \ldots, N\}$ as natural numbers where the empty string $\epsilon$ is represented by $[\epsilon] = 0$, and a non-empty string $i_0 i_1 \cdots i_k$ is represented by $[i_0 i_1 \cdots i_k] = N \cdot [i_1 \cdots i_k] + i_0$. So $[i_0 i_1 \cdots i_k] = i_0 + i_1 \cdot N + \cdots + i_k \cdot N^k$." (p. 301), with the example "assuming $N = 3$, the number $102$ encodes the candidate string $3313$ since $102 = 3 \cdot 33 + 3$, $33 = 3 \cdot 10 + 3$, $10 = 3 \cdot 3 + 1$ and $3 = 3 \cdot 0 + 3$. Conversely, the candidate string $112$ is mapped to $22 = 1 + 1 \cdot 3^1 + 2 \cdot 3^2$." (p. 301).

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 301.
