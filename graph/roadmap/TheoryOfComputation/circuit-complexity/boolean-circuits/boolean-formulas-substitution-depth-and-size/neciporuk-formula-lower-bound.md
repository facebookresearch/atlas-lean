# Nečiporuk's theorem: $\Omega(n^2 / \log n)$ Boolean formula lower bound over the full binary basis

The method of subfunction counting gives an $\Omega(n^2 / \log n)$ lower bound for explicit Boolean functions over the full binary basis $B_2$ of all $16$ binary Boolean connectives.

**Theorem (Nečiporuk, 1966).** Let $f : \{0, 1\}^n \to \{0, 1\}$ be a Boolean function, and let $V_1, \dots, V_m$ be a partition of the $n$ input variables into $m$ disjoint blocks. For each $i \in \{1, \dots, m\}$, let $s_i(f)$ denote the number of distinct subfunctions obtained from $f$ by fixing all variables outside $V_i$ to constants in $\{0, 1\}$. The minimum leaf count $L_{B_2}(f)$ (the minimum number of input-leaf occurrences) of any Boolean formula over the full binary basis $B_2$ computing $f$ satisfies the following bound, summing only over blocks with $s_i(f)>2$:

$$
L_{B_2}(f) \ge \frac{1}{4} \sum_{i:\,s_i(f)>2} \log_2 s_i(f).
$$

In particular, for element distinctness on $m\ge2$ blocks of $2\lceil\log_2 m\rceil$ bits each, with $n$ the total bit length, and for the indirect-storage-access functions on $n$ bits, $L_{B_2}(f) = \Omega\!\left(\frac{n^2}{\log n}\right)$.

## Depends on

Definitions of Boolean formulas over the full binary basis $B_2$ and their leaf count $L_{B_2}(f)$ are statement prerequisites still to be supplied, as listed below.

## Proof depends on

None.

## Expansion

Add a planned definition page for Boolean formulas over the full binary basis $B_2$ and their leaf count $L_{B_2}(f)$ (distinct from De Morgan formulas, where XOR requires multiple gates). Given a $B_2$-formula $F$ with $\ell_i$ leaves labeled by variables in block $V_i$, consider only indices with $s_i(f)>2$, for which $\ell_i>0$. Collapse all gates outside the Steiner tree spanned by those $\ell_i$ leaves into unary or binary functions of the remaining wires; show that the resulting compressed tree has at most $2\ell_i - 1$ internal edges, each taking one of at most $4$ unary functions of a single wire, yielding $s_i(f) \le 2^{4\ell_i}$ and hence $\ell_i \ge \frac{1}{4} \log_2 s_i(f)$ (Jukna, 2012, Chapter 6). Apply to element distinctness on $m\ge2$ blocks of $2\lceil\log_2 m\rceil$ bits each, with $n$ the total bit length. A block then has at least $m^2$ possible values, so fixing the other $m-1$ blocks to distinct values gives at least $\binom{m^2}{m-1}$ different subfunctions of each block.

## Sources

- E. I. Nečiporuk, "A Boolean function", *Soviet Mathematics Doklady* 7(4) (1966), 999–1000.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 6.
