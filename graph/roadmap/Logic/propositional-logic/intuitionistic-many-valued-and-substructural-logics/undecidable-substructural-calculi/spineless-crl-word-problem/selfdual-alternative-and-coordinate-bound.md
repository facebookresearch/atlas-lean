# Selfdual theorem of the alternative and coordinate bounds on orthogonal nonnegative vectors

For $n \geq 1$, call a vector $v \in \mathbb{R}^n$ *nonnegative* if $v(j) \geq 0$ for all $j \in \{1, \dots, n\}$, *strictly positive* (in the orthant notation $\mathbb{R}_+^n$) if $v$ is nonnegative and $v \neq \mathbf{0}$, and *$T$-positive* (for $T \subseteq \{1, \dots, n\}$) if $v$ is nonnegative and $v(j) > 0$ for some $j \in T$. Write $v \perp M$ (orthogonal to $M \subseteq \mathbb{R}^n$) when $\sum_{j=1}^n v(j) m(j) = 0$ for all $m \in M$. For $S \subseteq \{1, \dots, n\}$, let $M_S \subseteq \mathbb{R}^{|S|}$ denote the set of restrictions of vectors in $M$ to coordinates in $S$.

1. **Selfdual theorem of the alternative (Theorem 8.11 of Galatos and St. John; Theorem 27 of Perng).** Let $M \subseteq \mathbb{R}^n$ be a nonempty set of vectors and let $i \in \{1, \dots, n\}$. Then exactly one of the following holds:
   - there exists a nonnegative vector $v \in \mathbb{R}^n$ orthogonal to $M$ with $v(i) > 0$;
   - there exists a nonnegative vector $w \in \mathrm{span}(M)$ with $w(i) > 0$.
2. **Coordinate bound (Corollary 8.12 of Galatos and St. John).** Let $M \subseteq \mathbb{R}^n$ be nonempty and let $\emptyset \neq T \subseteq S \subseteq \{1, \dots, n\}$. If there is no $T$-positive vector $u \in \mathbb{R}_+^{|S|}$ orthogonal to $M_S$, then there exists $L \in \mathbb{N}$ such that for every vector $v \in \mathbb{R}_+^n$ orthogonal to $M$ and every $i \in T$,

$$
v(i) \leq L \cdot \max\{v(j) : j \in \{1, \dots, n\} \setminus S\},
$$

with the convention that the maximum over the empty set is $0$ (when $S = \{1, \dots, n\}$).

## Depends on

None.

## Proof depends on

- [Exists nonneg mul Vec eq iff](../../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/exists-nonneg-mul-vec-eq-iff.md)

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 8.5, Theorem 8.11 and Corollary 8.12 of arXiv:2005.00645v1.
- Cherng-tiao Perng, "On a class of theorems equivalent to Farkas's lemma", *Applied Mathematical Sciences* 11(44):2175–2184, 2017, doi:10.12988/ams.2017.77218: Theorem 5 (p. 2177), Theorem 27 (p. 2180), and Section 3 (pp. 2180–2183).
