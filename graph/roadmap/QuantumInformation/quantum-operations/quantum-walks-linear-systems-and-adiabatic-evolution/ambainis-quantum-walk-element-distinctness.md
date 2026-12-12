# Ambainis's theorem: O(n^{2/3}) quantum walk algorithm for Element Distinctness

A quantum walk on the Johnson graph decides Element Distinctness in $O(n^{2/3})$ quantum queries—beating both the $\Omega(n)$ classical query bound and naive Grover search ($O(n^{3/4})$)—and matching the $\Omega(n^{2/3})$ lower bound.

**Theorem (Ambainis, 2004/2007).** Given oracle access to a function $x : [n] \to [m]$ (queried via $|i, b\rangle \mapsto |i, b \oplus x_i\rangle$), the Element Distinctness problem—deciding whether there exist distinct indices $i \neq j \in [n]$ with $x_i = x_j$—can be solved with bounded two-sided error $\le 1/3$ using

$$
O\!\left(n^{2/3}\right)
$$

quantum queries (and $\tilde{O}(n^{2/3})$ time using history-independent quantum data structures). More generally, finding a $k$-collision (a $k$-tuple of distinct indices with equal values) takes $O(n^{k/(k+1)})$ quantum queries.

## Depends on

- [Johnson graph](../../../GraphTheory/algebraic-graph-theory/part-01/johnson-graphs/johnson-graph-2.md)

## Proof depends on

- [Johnson graph](../../../GraphTheory/algebraic-graph-theory/part-01/johnson-graphs/johnson-graph-2.md)

## Expansion

Formalize the Johnson graph $J(n, r)$ whose vertices are $r$-element subsets $S \subseteq [n]$ with edges between subsets differing by one element ($|S \cap S'| = r - 1$), together with Ambainis's quantum walk storing the queried values $\{(i, x_i) : i \in S\}$ in each vertex register. Setup costs $r$ queries; each walk step diffuses over an element in $S$ and an element outside $S$ using $2$ queries; and checking whether $S$ contains a colliding pair costs $0$ queries. Analyze the spectrum of the walk operator on the invariant subspace spanned by subset types (indexed by the number of colliding elements in $S$ and the extra register) to show that $O(\sqrt{r})$ walk steps per reflection and $O(n / r)$ phase-amplification iterations amplify the marked subspace to constant amplitude, giving total query cost $O(r + \frac{n}{r} \cdot \sqrt{r}) = O(r + n/\sqrt{r})$, which minimizes at $r = \lceil n^{2/3} \rceil$ to yield $O(n^{2/3})$ queries.

## Sources

- A. Ambainis, "Quantum walk algorithm for element distinctness", *SIAM Journal on Computing* 37(1) (2007), 210–239 (conference version: *FOCS 2004*, 22–31).
