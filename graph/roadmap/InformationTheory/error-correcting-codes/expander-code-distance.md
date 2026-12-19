# Expander code distance

Let $G$ be a simple graph and let $L$ and $R$ be finite sets of its vertices, the left vertices and the right vertices; in an expander code $G$ is bipartite with parts $L$ and $R$, but the statement does not need this, and $L$ and $R$ need not be disjoint. Let $C$ be the [binary code](distance-of-binary-expander-codes/expander-code.md) of vectors in $\mathbb{F}_2^L$ whose sum over the neighbours in $L$ of every right vertex is $0$ (even parity). A right vertex is a unique neighbour of a left set $S$ if it has exactly one neighbour in $S$. Let $k \ge 0$ be real, for example $k = \alpha \lvert L \rvert$ for a real $\alpha \ge 0$. If every nonempty left set $S$ with $\lvert S \rvert \le k$ has at least one unique neighbour, then the [minimum distance](linear-codes/min-dist.md) of $C$ exceeds $k$: every nonzero codeword has weight greater than $k$ (the zero code has infinite distance). The condition quantifies over nonempty sets only.

## Remarks

The source's claims beyond the statement above. Guruswami, Rudra and Sudan state the distance bound for bipartite expanders: "Let $G$ be an $(n, n - k, c, \gamma, c(1 - \varepsilon))$ bipartite expander with $\varepsilon < \frac{1}{2}$. Then $C(G)$ is a $[n, k', \gamma n + 1]_2$ code for some $k' \ge k$." (Theorem 11.3.6, p. 213), where $n$ is the number of left vertices and $k$ is not the cutoff of the statement above. Their proof (pp. 213–214) takes the unique neighbours from Lemma 11.3.4 (p. 212), which is part 2 of the [unique-neighbour lemma](../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-connectivity/unique-neighbour-lemma.md).

## Sources

- V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, draft of August 26, 2025, Definition 11.3.3, Lemma 11.3.4
  and Theorem 11.3.6; Section 11.6 credits the distance argument to M. Sipser and D. A. Spielman, Expander codes, IEEE
  Trans. Inform. Theory 42(6) (1996). <https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>
