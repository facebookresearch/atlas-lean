# Abboud–Vassilevska Williams: popular conjectures imply dynamic lower bounds

Abboud and Vassilevska Williams showed that, assuming the Strong Exponential Time Hypothesis, fully dynamic single-source reachability counting and strong connectivity on sparse graphs admit no algorithms with truly sublinear amortized update and query times, even with polynomial preprocessing.

**Theorem (Abboud–Vassilevska Williams, 2014).** Assume the Strong Exponential Time Hypothesis. Then for every $\varepsilon > 0$ and every constant $t \ge 1$ there is no fully dynamic algorithm on directed graphs with $n$ vertices and $m$ edges that, after preprocessing in time $O(n^t)$, supports edge insertions, edge deletions and queries in amortized time $O(m^{1 - \varepsilon})$ per operation, for either of the following problems:

1. $\#\mathrm{SSR}$: maintain the number of vertices reachable from a fixed source vertex $s$;
2. $\mathrm{SC2}$: maintain whether the graph has more than two strongly connected components.

## Expansion

The reduction starts from CNF-SAT on $N$ variables and $M$ clauses. Split the variables into a small set $U$ of $\delta N$ variables and the rest $W$. Build a sparse directed graph whose size is $2^{\delta N}\mathrm{poly}(N)$ from the partial assignments to $U$ and the clauses, so that the preprocessing $O(n^t)$ costs $2^{t\delta N}\mathrm{poly}(N)$, which is small for $\delta$ small relative to $t$ and $\varepsilon$. Then iterate over the $2^{(1-\delta)N}$ partial assignments to $W$; for each, perform $\mathrm{poly}(N)$ edge updates encoding which clauses it satisfies and one query, whose answer reveals whether some assignment to $U$ completes it to a satisfying assignment. With $m = 2^{\delta N}\mathrm{poly}(N)$, amortized time $m^{1-\varepsilon}$ per operation gives total time $2^{(1-\delta)N} \cdot 2^{(1-\varepsilon)\delta N}\mathrm{poly}(N) = 2^{(1 - \varepsilon\delta)N}\mathrm{poly}(N)$, contradicting SETH after sparsification. The other conjectures treated in the paper give separately parameterized statements for other problems and are not part of this page.

Key unstated prerequisites needed before this node is ready for formalization:

- Fully dynamic graph algorithms with preprocessing, amortized update and query time.
- The Strong Exponential Time Hypothesis and the split-and-list technique.
- Encoding clause satisfaction by a partial assignment into reachability and strong connectivity.

## Depends on

- [Dynamic graph problems](../fine-grained-hypotheses/dynamic-graph-problems.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Dynamic graph problems](../fine-grained-hypotheses/dynamic-graph-problems.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Sources

- A. Abboud and V. Vassilevska Williams, "Popular conjectures imply strong lower bounds for dynamic problems", 55th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2014), 434–443, [doi:10.1109/FOCS.2014.53](https://doi.org/10.1109/FOCS.2014.53) (Theorem 5.1).
