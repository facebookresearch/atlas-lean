# Expander code distance

Let $G$ be a simple graph and let $L$ and $R$ be finite sets of its vertices, the left vertices and the right vertices; in an expander code $G$ is bipartite with parts $L$ and $R$, but the statement does not need this. Let $C$ be the [binary code](distance-of-binary-expander-codes/expander-code.md) of vectors in $\mathbb{F}_2^L$ whose sum over the neighbours in $L$ of every right vertex is $0$ (even parity). A right vertex is a unique neighbour of a left set $S$ if it has exactly one neighbour in $S$. Let $k \ge 0$ be real, for example $k = \alpha \lvert L \rvert$. If every nonempty left set $S$ with $\lvert S \rvert \le k$ has at least one unique neighbour, then the [minimum distance](linear-codes/min-dist.md) of $C$ exceeds $k$: every nonzero codeword has weight greater than $k$ (the zero code has infinite distance). The condition quantifies over nonempty sets only.

## Remarks

For a bipartite graph whose left vertices all have degree $D$, a left set $S$ with more than $(D/2)\lvert S \rvert$ neighbours in total has a unique neighbour, by the [unique-neighbour lemma](../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-connectivity/unique-neighbour-lemma.md) (Guruswami, Rudra and Sudan, Lemma 11.3.4), which gives $2\lvert N(S) \rvert \le \lvert U(S) \rvert + D \lvert S \rvert$ for the sets $N(S)$ of neighbours and $U(S)$ of unique neighbours. The resulting distance bound under expansion is the Lean theorem `Cslib.CodingTheory.expanderCode_minDist_gt_of_expansion`.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, draft of August 26, 2025, Definition 11.3.3, Lemma 11.3.4
  and Theorem 11.3.6; Section 11.6 credits the distance argument to M. Sipser and D. A. Spielman, Expander codes, IEEE
  Trans. Inform. Theory 42(6) (1996). <https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>
