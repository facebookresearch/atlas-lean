# Slices and slice closures of sets of vectors

A set $K \subseteq \mathbb N^k$ is a *slice* if for all $\mathbf u, \mathbf v, \mathbf w \in \mathbb N^k$ the memberships $\mathbf u \in K$, $\mathbf u + \mathbf v \in K$ and $\mathbf u + \mathbf w \in K$ imply $\mathbf u + \mathbf v + \mathbf w \in K$; the vector $\mathbf u + \mathbf v + \mathbf w$ is said to be obtained from $\mathbf u$, $\mathbf u + \mathbf v$, $\mathbf u + \mathbf w$ by the *slice operation*. The intersection of any family of slices is a slice. Hence every $K \subseteq \mathbb N^k$ is contained in a smallest slice, the *slice closure* $\mathcal S^\omega(K)$ of $K$: the intersection of all slices that include $K$. For a finite alphabet $\Sigma$ the monoid $\mathbb N^\Sigma$ of maps $\Sigma \to \mathbb N$ with pointwise addition is identified with $\mathbb N^{|\Sigma|}$, so the same definitions apply to subsets of $\mathbb N^\Sigma$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Examples of slices, with the source's wording (Section 2, Example 6): "For a matrix $A \in \mathbb Z^{n\times k}$ and a vector $\mathbf b \in \mathbb N^n$, the solution set $\{\mathbf x \in \mathbb N^k \mid A\mathbf x = \mathbf b\}$ is a slice"; every upward closed subset of $\mathbb N^k$ is a slice; so is every subtractive submonoid ($\mathbf u, \mathbf u + \mathbf v \in K$ imply $\mathbf v \in K$). The source also records that the slice closure is the union $\bigcup_{i \ge 0} \mathcal S^i(K)$ of the iterates of the one-step operator $\mathcal S(K) = \{\mathbf u + \mathbf v + \mathbf w \mid \mathbf u, \mathbf u + \mathbf v, \mathbf u + \mathbf w \in K\}$.

## Sources

- Samuel Eilenberg and Marcel-Paul Schützenberger, "Rational sets in commutative monoids", *Journal of Algebra* 13 (1969), 173–191, <https://doi.org/10.1016/0021-8693(69)90070-2>: where slices were introduced, as cited by the next source.
- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 2 ("Slices and slice closures", Example 6) and Section 3.2 (the one-step operator $\mathcal S$).
