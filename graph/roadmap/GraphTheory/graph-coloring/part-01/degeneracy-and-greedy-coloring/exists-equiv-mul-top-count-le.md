# Rankings of set systems with few sets topped at each rank

Let $\beta$ be a finite type with $n$ elements and let $S_i \subseteq \beta$ for $i$ in a finite
type $I$. For a ranking $e : \beta \to \{0, \dots, n - 1\}$ and a natural number $v$, let
$t_e(v)$ be the number of $i \in I$ such that $S_i$ is nonempty and
$\max_{y \in S_i} e(y) = v$. Then there is a bijection $e : \beta \to \{0, \dots, n - 1\}$ such
that

$$(v + 1)\ t_e(v) \le \sum_{i \in I} |S_i|$$

for every natural number $v$.

The proof uses the smallest-last order of Szekeres and Wilf and of Matula and Beck, which ranks
last an element of $\beta$ lying in the fewest sets $S_i$, then removes it with the sets
containing it and ranks the other elements in the same way; this bound for sets $S_i$ of any
size is formalized here.
