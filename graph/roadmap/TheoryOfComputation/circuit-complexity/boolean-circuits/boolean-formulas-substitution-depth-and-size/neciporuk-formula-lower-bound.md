# Neciporuk's theorem: formula and branching-program lower bound via subfunction counts

Any Boolean function with many distinct subfunctions across disjoint variable blocks requires large Boolean formulas (over the full binary basis $B_2$) and large branching programs, giving explicit $\Omega(n^2 / \log n)$ formula lower bounds.

**Theorem (Neciporuk, 1966).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function and let $V_1, \dots, V_m$ be pairwise disjoint blocks of input variables. For each $i \in \{1, \dots, m\}$, let $s_i(f)$ be the number of distinct subfunctions of $f$ on variables $V_i$ obtainable by fixing all variables outside $V_i$ to constants in $\{0, 1\}$. Then:

1. The minimum leaf count $L_{B_2}(f)$ (input-leaf occurrences, as in `leaf-size.md`) of any Boolean formula over the full binary basis $B_2$ (all $16$ binary Boolean connectives) computing $f$ satisfies $L_{B_2}(f) \ge \frac{1}{4} \sum_{i=1}^m \log_2 s_i(f)$.
2. Over all blocks with $s_i(f) \ge 4$, the minimum size $\mathrm{BP}(f)$ (number of nodes) of any deterministic branching program computing $f$ satisfies $\mathrm{BP}(f) = \Omega\!\left(\sum_{i : s_i(f) \ge 4} \frac{\log_2 s_i(f)}{\log_2 \log_2 s_i(f)}\right)$.

Applied to the Element Distinctness function or the Indirect Storage Access function on $n$ bits, this yields $L_{B_2}(f) = \Omega(n^2 / \log n)$ and $\mathrm{BP}(f) = \Omega(n^2 / \log^2 n)$.

## Depends on

- [Leaf Size](../../minimum-circuit-size-problem/leaf-size.md)
- [Is Formula](../../minimum-circuit-size-problem/is-formula.md)
- [Branching Program](../../../complexity-classes/catalytic-space-and-tree-evaluation/space-efficient-circuit-and-tree-evaluation/branching-program.md)

## Proof depends on

None.

## Expansion

Add a planned definition page for full-binary-basis ($B_2$) Boolean formulas (note that `boolean-formula.md` covers only $\{\land, \lor, \neg\}$, whereas $B_2$ includes XOR as a single binary gate). For a $B_2$-formula $F$ with $k_i$ leaves labeled by variables from $V_i$, consider the minimal subtree induced by those $k_i$ leaves and compress every maximal path of degree-2 nodes into a single binary gate parameterized by a $2$-bit truth table determined by the variables outside $V_i$. Count the resulting at most $2k_i - 1$ nodes and edges to show that at most $2^{4 k_i}$ distinct subfunctions on $V_i$ can be realized as the outside variables vary, hence $k_i \ge \frac{1}{4}\log_2 s_i(f)$. Summing over disjoint blocks $V_1, \dots, V_m$ yields the formula bound; prove the analogous graph-counting bound for branching programs (a sub-program on $b_i$ nodes labeled by $V_i$ realizes at most $(b_i + 2)^{2 b_i + 1}$ subfunctions) and instantiate on Element Distinctness.

## Sources

- E. I. Neciporuk, "On a Boolean function", *Soviet Mathematics Doklady* 7(4) (1966), 999–1000.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 6.
