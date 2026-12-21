# Models of the snake axiomatization encode snakes

Every $N$-snake with $N \ge 1$ or $N = \infty$ expands to a model of the snake axiomatization $\varphi_{\mathbb S}$; conversely, every model of $\varphi_{\mathbb S} \land \forall x_1\,\neg L(x_1)$ receives a unary-preserving injective homomorphism from the infinite snake $\mathfrak S_\infty$, and every finite model of $\varphi_{\mathbb S}$ receives one from some finite snake $\mathfrak S_N$ ($N \ge 1$) sending its final pair into $L$.

**Statement to establish (a corrected form of Lemma 5.3 of Bednarczyk and Kieroński; see `## Expansion`).** Let $\varphi_{\mathbb S}$ be [the snake axiomatization](snake-axiomatization.md) over $\sigma^+ = \{B, T_0, T_1, T_2, E, H, V, P, L, \bar H\}$, evaluated over structures in which $P$ is transitive, and let $\mathfrak S_N$ ($N \in \mathbb N \cup \{\infty\}$) be the [snake structures](snake-structures.md) over $\sigma$.

1. **(A)** For every $N \in (\mathbb N \setminus \{0\}) \cup \{\infty\}$, expanding $\mathfrak S_N$ by $\bar H^{\mathfrak S_N} := P^{\mathfrak S_N} \setminus H^{\mathfrak S_N}$ and $L^{\mathfrak S_N} := \{(N, m) \in \mathbb S_N\}$ (for finite $N \ge 1$) or $L^{\mathfrak S_\infty} := \emptyset$ (for $N = \infty$) yields a $\sigma^+$-model of $\varphi_{\mathbb S}$ (which is finite when $N < \infty$, and satisfies $\forall x_1\,\neg L(x_1)$ when $N = \infty$).
2. **(B)** For every structure $\mathfrak A$ over a signature extending $\sigma^+$ with $P^{\mathfrak A}$ transitive, if $\mathfrak A \models \varphi_{\mathbb S} \land \forall x_1\,\neg L(x_1)$, then there exists an injective homomorphism $\mathfrak f : \mathbb S_\infty \to A$ from $\mathfrak S_\infty$ into the $\sigma$-reduct of $\mathfrak A$ preserving satisfaction and dissatisfaction of every unary predicate $U \in \{B, T_0, T_1, T_2, E\}$.
3. **(C)** For every finite structure $\mathfrak A$ over a signature extending $\sigma^+$ with $P^{\mathfrak A}$ transitive, if $\mathfrak A \models \varphi_{\mathbb S}$, then there exist $N \in \mathbb N \setminus \{0\}$ and an injective homomorphism $\mathfrak f : \mathbb S_N \to A$ from $\mathfrak S_N$ into the $\sigma$-reduct of $\mathfrak A$, preserving satisfaction and dissatisfaction of every unary predicate $U \in \{B, T_0, T_1, T_2, E\}$, such that $\mathfrak f(N, M) \in L^{\mathfrak A}$ for the final pair $(N, M)$ of $\mathbb S_N$.

## Remarks

This corrects Lemma 5.3 of Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97), proved in Appendix C.3 (pp. 19–20) of the extended version arXiv:2509.09218v1, an unrefereed preprint, in three places. First, in part (A), the source quantifies over all (finite) snakes without excluding $N = 0$; the page restricts to $N \ge 1$ and $N = \infty$. Second, in parts (B) and (C), as in [Extending a snake embedding by one step](snake-extension-lemma.md), the homomorphism preserves satisfaction and dissatisfaction of the unary predicates of $\sigma$ rather than the diagonal atom $P(x_1, x_1)$. Third, in part (C), KR 2025 (p. 97) prints $\mathfrak f(N, M) \in L^{\mathfrak A} \cap T_0^{\mathfrak A}$ for the final pair $(N, M)$, whereas Appendix C.3 (p. 20) establishes $\mathfrak f(N, M) \in L^{\mathfrak A}$ without $T_0^{\mathfrak A}$; the page keeps the condition $\mathfrak f(N, M) \in L^{\mathfrak A}$ and records $N \ge 1$.

## Depends on

- [Snake structures](snake-structures.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

- [Extending a snake embedding by one step](snake-extension-lemma.md)

## Expansion

No settled source proves the statement above, so this page stays an expansion note. The lemma printed in KR 2025 (Section 5, Lemma 5.3, p. 97) differs from it in the three places listed under Remarks, and its only proof is Appendix C.3 (pp. 19–20) of the unrefereed preprint arXiv:2509.09218v1, which rests on the one-step extension of Appendix C.2 ([Extending a snake embedding by one step](snake-extension-lemma.md)). A complete expansion needs a settled source proving the corrected statement, or a complete proof checked in review.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, Lemma 5.3, p. 97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Section 5, Lemma 5.3, p. 9; Appendix C.3, pp. 19–20.
