# Zero products encode correspondence with prescribed ends

A list of dominoes can be represented by distinct $3 \times 3$ integer matrices so that a product vanishes exactly when its index sequence contains a solution with prescribed first and last dominoes.

Let $b \ge 2$ and $k \ge 2$ be integers. Take a list of $k$ [dominoes](../../post-correspondence-problem/domino.md) $(u_i,v_i)$ over $\{1,\ldots,b\}$. Empty words and repeated dominoes are allowed. For a word $w$ of indices in $\{1,\ldots,k\}$, write $u_w$ and $v_w$ for the concatenations in that order, both empty for the empty word. Call $w$ a *match* if

$$
w = 1\,s\,k,\qquad s \in \{2,\ldots,k-1\}^*,\qquad u_w = v_w.
$$

The middle word $s$ may be empty, and must be empty if $k=2$.

**Theorem.** There is a uniform algorithm assigning to each such list pairwise distinct matrices $M_1,\ldots,M_k \in \mathbb Z^{3\times3}$ with the following properties:

- For every nonempty word $i_1\cdots i_t$ of indices, $M_{i_1}\cdots M_{i_t}=0$ if and only if the word contains a match as a contiguous factor.
- For fixed $b$ and $k$, the algorithm computes $M_1$ from $(u_1,v_1)$ alone, and $M_2,\ldots,M_k$ depend only on the dominoes numbered $2,\ldots,k$.

## Depends on

- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)
- [PCP solution](../../post-correspondence-problem/is-solution.md)

## Proof depends on

None.

## Expansion

The ingredients to state separately are the injective matrix coding of pairs of words under concatenation and the vanishing criterion for products with rank-one factors.

## Sources

- V. Halava, T. Harju and M. Hirvensalo, "Undecidability Bounds for Integer Matrices Using Claus Instances", *International Journal of Foundations of Computer Science* 18(5) (2007), pp. 931–948, doi:10.1142/S0129054107005066; read in the authors' copy, Section 3, p. 6, equations (3.1) and (3.3), for the definitions of the word code and Paterson's matrix encoding of pairs.

The characterisation by contiguous factors with the first domino encoded separately is derived here.
