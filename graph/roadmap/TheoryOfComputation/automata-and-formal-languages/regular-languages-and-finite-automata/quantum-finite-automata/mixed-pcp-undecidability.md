# The mixed modification of the Post correspondence problem is undecidable

Let $\Sigma$ have $n$ letters and let $\Delta = \{a,b\}$ have two. The input consists of two monoid morphisms
$h,g : \Sigma^* \to \Delta^*$, specified by the pair of words $h(x),g(x)$ for each letter $x \in \Sigma$.

The mixed modification of the [Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md)
asks whether there are a nonempty word $x_1 \cdots x_k$ over $\Sigma$ and two sequences of morphisms
$h_1,\ldots,h_k$ and $g_1,\ldots,g_k$ with $h_j,g_j \in \{h,g\}$ for every $j$, such that

$$
h_1(x_1) \cdots h_k(x_k) = g_1(x_1) \cdots g_k(x_k)
$$

and $h_j \ne g_j$ for at least one position $j$. The choices may vary from one occurrence of a letter to the next.

**Theorem.** For each fixed $n \ge 9$ this problem is undecidable (Cassaigne, Karhumäki and Harju).
For $n = 9$ it remains undecidable when the input is restricted to
[Claus instances](../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)
(Halava, Harju and Hirvensalo).

## Depends on

- [The Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [The Post correspondence problem is undecidable for Claus instances of size 7](../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md), for its definition of a Claus instance
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion gives the undecidable problems and computable reductions underlying the nine-letter bound and its Claus restriction.

## Sources

- P. C. Bell and M. Hirvensalo, "On injectivity of quantum finite automata", *Journal of Computer and System Sciences* 122:19–33, 2021, doi:10.1016/j.jcss.2021.05.002; numbering of the version arXiv:1907.01471v2: Theorems 1 and 2 (the mixed modification of the Post correspondence problem).
