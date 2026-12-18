# The octant tiling problem

For $N \in \mathbb N \cup \{\infty\}$, the $N$-octant is the lower triangle $\mathbb O_N = \{(n, m) \in \mathbb N^2 : m \le n \le N\}$; the infinite octant tiling problem asks whether a given finite tiling system with horizontal and vertical matching relations covers $\mathbb O_\infty$.

Let $\mathbb N = \{0, 1, 2, \dots\}$. For each $N \in \mathbb N \cup \{\infty\}$, the *$N$-octant* (the lower triangle of $\mathbb N \times \mathbb N$ up to column $N$) is

$$
\mathbb O_N := \{(n, m) \in \mathbb N^2 : m \le n \le N\},
$$

where $n \le \infty$ holds for every $n \in \mathbb N$. In particular, the *infinite octant* is $\mathbb O_\infty = \{(n, m) \in \mathbb N^2 : m \le n\}$, and the *$0$-octant* is the singleton $\mathbb O_0 = \{(0, 0)\}$.

A *tiling system* is a triple $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$, where $\mathcal T$ is a finite set of *tiles* (possibly empty) and $\mathcal V, \mathcal H \subseteq \mathcal T \times \mathcal T$ are binary relations specifying allowed vertical and horizontal adjacent pairs, as in [the quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md). A tiling system $\mathcal D$ *covers* $\mathbb O_N$ if there exists a function $\xi : \mathbb O_N \to \mathcal T$ such that:

- $(\xi(n, m), \xi(n + 1, m)) \in \mathcal H$ for all $(n, m) \in \mathbb O_N$ with $(n + 1, m) \in \mathbb O_N$;
- $(\xi(n, m), \xi(n, m + 1)) \in \mathcal V$ for all $(n, m) \in \mathbb O_N$ with $(n, m + 1) \in \mathbb O_N$.

In the degenerate case $\mathcal T = \emptyset$, $\mathcal D$ covers no $\mathbb O_N$ because $(0, 0) \in \mathbb O_N$. When $N = 0$ and $\mathcal T \neq \emptyset$, no adjacent pairs exist in $\mathbb O_0$, so every constant map $\mathbb O_0 \to \mathcal T$ is a valid covering.

Taking tiles to be elements of finite subsets of $\mathbb N$ and fixing a canonical primitive-recursive injective encoding $\langle \cdot \rangle$ of finite tiling systems $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$ into $\mathbb N$ (coding finite sets of natural numbers and pairs via standard primitive-recursive list and pairing encodings, with primitive-recursive partial decoding, making the type of finite tiling systems primcodable), the *(infinite) octant tiling problem* is the predicate on finite tiling systems $\mathcal D$ (coded via $\langle \cdot \rangle$) asserting that $\mathcal D$ covers $\mathbb O_\infty$.

## Remarks

The definition of $\mathbb O_N$, tiling systems $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$ and coverings follows Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97). That text prints $\xi : \mathbb O^2 \to \mathcal T$ and quantifies over pairs $(n, m), (n, m + 1) \in \mathbb O^2$ without repeating $(n + 1, m) \in \mathbb O$; the page writes the intended domain $\mathbb O_N$ and both boundary-guarded adjacency conditions, and adds the primitive-recursive encoding and explicit degenerate cases. KR 2025 (Section 5, p. 97; see also Lemma C.7 in Appendix C.4, p. 20 of arXiv:2509.09218v1, an unrefereed preprint) phrases the problem as covering *some (finite) octant*; the page takes the infinite problem as covering $\mathbb O_\infty$, as in Bresolin et al. and in the general case of Appendix C.4. Bresolin et al. (authors' copy, 7 pages, Section 5, proof of Theorem 17, p. 6) state the problem for Wang tiles on the second octant $\mathcal O = \{(i, j) \in \mathbb N^2 : 0 \le i \le j\}$, which corresponds to $\mathbb O_\infty$ under the coordinate swap $(i, j) \mapsto (j, i)$ exchanging horizontal and vertical matching relations.

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, p. 97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Appendix C.4, Lemma C.7, p. 20.
- D. Bresolin, D. Della Monica, V. Goranko, A. Montanari and G. Sciavicco, "Metric Propositional Neighborhood Logics: Expressiveness, Decidability, and Undecidability", authors' copy, 7 pages, <https://www.math.unipd.it/~bresolin/papers/ecai2010.pdf>: Section 5, proof of Theorem 17, p. 6; published in *ECAI 2010: 19th European Conference on Artificial Intelligence*, Frontiers in Artificial Intelligence and Applications 215, IOS Press, 2010, pp. 695–700, [doi:10.3233/978-1-60750-606-5-695](https://doi.org/10.3233/978-1-60750-606-5-695) (not read; unverified).
