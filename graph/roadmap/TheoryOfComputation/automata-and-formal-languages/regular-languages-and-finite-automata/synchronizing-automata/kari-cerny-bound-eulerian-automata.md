# Kari's reset bound for Eulerian automata

Every synchronizing automaton whose underlying graph is Eulerian has a reset word of length at most the square of n minus three n plus three, confirming the Černý bound for this class.

**Theorem (Kari, 2003).** Let $\mathcal{A} = (Q, \Sigma, \delta)$ be a complete deterministic automaton with $n = |Q| \ge 2$ states. Call $\mathcal{A}$ *Eulerian* if its underlying multigraph (one edge $q \to \delta(q, a)$ for each $q \in Q$ and $a \in \Sigma$) is strongly connected and every state has in-degree $|\Sigma|$. If $\mathcal{A}$ is Eulerian and synchronizing (some word $w$ maps all states to one state), then it has a synchronizing word of length at most $n^2 - 3n + 3 = (n - 2)(n - 1) + 1$.

## Expansion

For a letter $a$ let $M_a$ be the $0/1$ matrix with $(M_a)_{pq} = 1$ exactly when $\delta(p, a) = q$, and for $S \subseteq Q$ let $[S]$ be its characteristic column vector, so that $[\delta^{-1}(S, a)] = M_a [S]$ and $|\delta^{-1}(S, a)| = \mathbf{1}^{\mathsf T} M_a [S]$. Individual letters need not preserve sizes of preimages: in a two-state automaton with one letter sending both states to the first state and another sending both to the second, which is strongly connected and Eulerian, the column sums of the two letter matrices are $(2, 0)$ and $(0, 2)$. What the Eulerian condition gives is the aggregate property: every column of $M = \sum_{a \in \Sigma} M_a$ sums to $|\Sigma|$, i.e. $\mathbf{1}^{\mathsf T} M = |\Sigma|\, \mathbf{1}^{\mathsf T}$, so the average matrix $M / |\Sigma|$ has $\mathbf{1}^{\mathsf T}$ as a left eigenvector with eigenvalue $1$. Consequently, for every $k \ge 0$, the average of $|\delta^{-1}(S, w)|$ over all $|\Sigma|^k$ words $w$ of length $k$ equals $|S|$: either every word of length $k$ preserves the size of the preimage of $S$, or some word of length $k$ strictly increases it.

Kari's extension lemma uses this together with a dimension argument: if $\mathcal{A}$ is Eulerian and synchronizing and $S \subseteq Q$ satisfies $1 \le |S| \lt n$, then some word $w$ of length at most $n - 1$ has $|\delta^{-1}(S, w)| \gt |S|$. (Kari proves it by combining the averaging identity with the fact that the subspaces spanned by the vectors $[\delta^{-1}(S, w)]$ for $|w| \le k$ increase with $k$ and stabilize by $k = n - 1$; that not every word preserves the size of the preimage of $S$ is witnessed by a reset word, under which the preimage of $S$ is $\emptyset$ or $Q$.) Since a synchronizing automaton has a non-injective letter, some state $q$ and letter $a$ have $|\delta^{-1}(\{q\}, a)| \ge 2$. Starting from $\{q\}$, one letter reaches a preimage of size at least $2$, and at most $n - 2$ further extensions, each by a word of length at most $n - 1$, reach the whole of $Q$; the concatenation of these words, read in reverse order of construction, is a reset word of length at most $1 + (n - 2)(n - 1) = n^2 - 3n + 3$. The Černý conjecture is neither assumed nor used.

Key unstated prerequisites needed before this node is ready for formalization:

- Synchronizing automata, reset words and preimages $\delta^{-1}(S, w)$ of sets of states.
- The aggregate eigenvector identity $\mathbf{1}^{\mathsf T} \sum_a M_a = |\Sigma|\, \mathbf{1}^{\mathsf T}$ for Eulerian automata and the resulting averaging of preimage sizes over all words of a given length.
- Kari's extension lemma: every $S$ with $1 \le |S| \lt n$ has a preimage of strictly larger size under some word of length at most $n - 1$.
- Existence of a non-injective letter in a synchronizing automaton with $n \ge 2$ states.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Proof depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)

## Sources

- J. Kari, "Synchronizing finite automata on Eulerian digraphs", *Theoretical Computer Science* 295 (2003), 223–232, [https://doi.org/10.1016/S0304-3975(02)00405-X](https://doi.org/10.1016/S0304-3975(02)00405-X) (main theorem: reset words of length at most $n^2 - 3n + 3$ for synchronizing Eulerian automata).
