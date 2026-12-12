# Abboud–Bringmann–Hermelin–Shabtay: SETH-based lower bounds for subset sum

Abboud, Bringmann, Hermelin and Shabtay proved that, assuming the Strong Exponential Time Hypothesis, Subset Sum with target T cannot be solved in time T to the 1 minus epsilon times 2 to the delta n, so Bellman's dynamic program is essentially optimal.

**Theorem (Abboud–Bringmann–Hermelin–Shabtay, 2019).** In Subset Sum, given positive integers $a_1, \ldots, a_n$ and a target $T$, decide whether $\sum_{i \in S} a_i = T$ for some $S \subseteq [n]$; Bellman's dynamic program solves it in time $O(nT)$. The numbers are given in binary, and running times are measured on the word RAM with words of $\Theta(\log(nT))$ bits and unit-cost word operations. (The reduction below tolerates only overheads that are polylogarithmic in $T$, or more generally $2^{o(N)}$ in the number $N$ of SAT variables; a polynomial slowdown such as $T \mapsto T^2$ would destroy the $T^{1-\varepsilon}$ improvement for $\varepsilon < 1/2$.) Assume the Strong Exponential Time Hypothesis. Then for every $\varepsilon > 0$ there is $\delta > 0$ such that Subset Sum cannot be solved in time $O(T^{1 - \varepsilon} \cdot 2^{\delta n})$.

## Expansion

The core is the source's Theorem 5: for every $k \ge 3$ and every $a > 0$ there is a constant $C_{k,a}$ such that a $k$-CNF formula $\varphi$ on $N$ variables can be transformed, in time $2^{aN} \mathrm{poly}(N)$, into at most $\lceil 2^{aN}\rceil$ Subset Sum instances, each with at most $C_{k,a} N$ items (positive integers in binary) and target at most $2^{(1 + 2a)N}$, such that $\varphi$ is satisfiable if and only if at least one instance is a yes-instance. The construction first sparsifies $\varphi$, then converts it into a structured constraint satisfaction problem on groups of variables, encodes each group's choices and their effect on the clauses into digit blocks of the items (with separating zero digits so that carries cannot simulate satisfaction), and splits the clause constraints over the $2^{aN}$ instances by guessing slack values, which is what keeps both the number of items linear and the target close to $2^{N}$.

First let $0 < \varepsilon < 1$ and suppose Subset Sum is solvable in time $O(T^{1-\varepsilon} 2^{\delta n})$. By SETH there is $k$ such that $k$-SAT on $N$ variables is not solvable in time $O(2^{(1 - \varepsilon/8)N})$. Choose $a > 0$ with $a + (1 + 2a)(1 - \varepsilon) \le 1 - \varepsilon/2$ (possible because the left side tends to $1 - \varepsilon$ as $a \to 0$), then $\delta = \varepsilon/(4 C_{k,a})$. Since $1 - \varepsilon > 0$ and $T \le 2^{(1+2a)N}$, each instance costs $O(2^{(1+2a)N(1-\varepsilon)} \cdot 2^{\delta C_{k,a}N})$, so solving all of them costs at most $\lceil 2^{aN}\rceil \cdot 2^{(1+2a)N(1-\varepsilon)} \cdot 2^{\varepsilon N/4} \cdot \mathrm{poly}(N) \le 2^{(1 - \varepsilon/4)N} \mathrm{poly}(N) = O(2^{(1 - \varepsilon/8)N})$, a contradiction. For $\varepsilon \ge 1$, an algorithm with running time $O(T^{1-\varepsilon}2^{\delta n})$ also runs in time $O(T^{1/2}2^{\delta n})$ because $T \ge 1$, so the case $\varepsilon = 1/2$ applies with $\delta(\varepsilon) = \delta(1/2)$. Hence $\delta$ depends only on $\varepsilon$ (through $k$ and $a$).

Key unstated prerequisites needed before this node is ready for formalization:

- The Strong Exponential Time Hypothesis and the sparsification lemma.
- The source's Theorem 5: the reduction from $k$-SAT to $2^{aN}$ Subset Sum instances with $C_{k,a} N$ items and targets at most $2^{(1+2a)N}$, via a structured CSP and carry-free digit encodings.
- The parameter calculation deriving $\delta$ from $\varepsilon$.

## Depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)
- [Impagliazzo–Paturi–Zane sparsification lemma](../fine-grained-hypotheses/impagliazzo-paturi-zane-sparsification.md)

## Sources

- A. Abboud, K. Bringmann, D. Hermelin and D. Shabtay, "SETH-based lower bounds for subset sum and bicriteria path", ACM Transactions on Algorithms 18(1) (2022), Article 6, [doi:10.1145/3450524](https://doi.org/10.1145/3450524) (Theorem 1, the $T^{1-\varepsilon}2^{\delta n}$ lower bound, and Theorem 5, the reduction from $k$-SAT to $2^{aN}$ instances with $C_{k,a}N$ items and targets at most $2^{(1+2a)N}$; conference version in SODA 2019, [doi:10.1137/1.9781611975482.3](https://doi.org/10.1137/1.9781611975482.3)).
