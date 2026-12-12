# Neciporuk's theorem: formula and branching-program lower bound via subfunction counts

Any Boolean function with many distinct subfunctions across disjoint variable blocks requires large Boolean formulas (over the full binary basis $B_2$) and large branching programs, giving explicit $\Omega(n^2 / \log n)$ formula lower bounds.

**Theorem (Neciporuk, 1966).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function and let $V_1, \dots, V_m$ be pairwise disjoint blocks of input variables. For each $i \in \{1, \dots, m\}$, let $s_i(f)$ be the number of distinct subfunctions of $f$ on variables $V_i$ obtainable by fixing all variables outside $V_i$ to constants in $\{0, 1\}$. Then:

1. The minimum leaf count $L_{B_2}(f)$ of any Boolean formula over the full binary basis $B_2$ computing $f$ satisfies $L_{B_2}(f) \ge \frac{1}{4} \sum_{i=1}^m \log_2 s_i(f)$.
2. The minimum size $\mathrm{BP}(f)$ of any deterministic branching program computing $f$ satisfies $\mathrm{BP}(f) = \Omega\!\left(\sum_{i=1}^m \frac{\log s_i(f)}{\log \log s_i(f)}\right)$.

Applied to the Element Distinctness function or the Indirect Storage Access function on $n$ bits, this yields $L_{B_2}(f) = \Omega(n^2 / \log n)$ and $\mathrm{BP}(f) = \Omega(n^2 / \log^2 n)$.

## Depends on

- [Boolean formula](boolean-formula.md)
- [Size](size.md)

## Proof depends on

- [Boolean formula](boolean-formula.md)
- [Size](size.md)

## Expansion

For a formula $F$ over $B_2$ with $k_i$ leaves labeled by variables from $V_i$, consider the minimal subtree induced by those $k_i$ leaves and compress every maximal path of degree-2 nodes into a single binary gate parameterized by a $2$-bit truth table determined by the variables outside $V_i$. Count the resulting at most $2k_i - 1$ nodes and edges to show that at most $2^{4 k_i}$ distinct subfunctions on $V_i$ can be realized as the outside variables vary, hence $k_i \ge \frac{1}{4}\log_2 s_i(f)$. Summing over disjoint blocks $V_1, \dots, V_m$ yields the formula bound; prove the analogous counting bound for branching programs and instantiate on Element Distinctness.

## Sources

- E. I. Neciporuk, "On a Boolean function", *Soviet Mathematics Doklady* 7(4) (1966), 999–1000.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012.
