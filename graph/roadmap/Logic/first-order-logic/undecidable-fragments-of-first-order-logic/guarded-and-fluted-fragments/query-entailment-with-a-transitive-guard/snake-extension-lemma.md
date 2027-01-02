# Extending a snake embedding by one step

In any model of the snake axiomatization $\varphi_{\mathbb S}$, an injective homomorphism from an initial segment $\mathfrak S_{(N, M)}$ of the infinite snake that preserves satisfaction and dissatisfaction of the unary snake predicates extends by one step along the snake ordering $<_{\mathbb S}$ unless $(N, M)$ is final and its image carries $L$.

**Statement to establish (a corrected form of Lemma 5.2 of Bednarczyk and Kieroński; see `## Expansion`).** Let $\mathfrak A$ be a structure over a signature extending $\sigma^+ = \{B, T_0, T_1, T_2, E, H, V, P, L, \bar H\}$ such that $P^{\mathfrak A}$ is transitive and $\mathfrak A \models \varphi_{\mathbb S}$, where $\varphi_{\mathbb S}$ is [the snake axiomatization](snake-axiomatization.md). Let $(N, M) \in \mathbb S_\infty$, and let $\mathfrak f : \mathbb S_{(N, M)} \to A$ be an injective homomorphism from the initial segment $\mathfrak S_{(N, M)}$ of [the infinite snake](snake-structures.md) into the $\sigma$-reduct of $\mathfrak A$ that preserves satisfaction and dissatisfaction of every unary predicate $U \in \{B, T_0, T_1, T_2, E\}$:

$$
(n, m) \in U^{\mathfrak S_{(N, M)}} \iff \mathfrak f(n, m) \in U^{\mathfrak A} \qquad \text{for all } (n, m) \in \mathbb S_{(N, M)}.
$$

Suppose that either $(N, M)$ is not a final pair or $\mathfrak f(N, M) \notin L^{\mathfrak A}$. Let $(N', M') \in \mathbb S_\infty$ be the immediate successor of $(N, M)$ under the snake ordering $<_{\mathbb S}$. Then there exists an injective homomorphism $\mathfrak g : \mathbb S_{(N', M')} \to A$ from $\mathfrak S_{(N', M')}$ into the $\sigma$-reduct of $\mathfrak A$, extending $\mathfrak f$ on $\mathbb S_{(N, M)}$, that preserves satisfaction and dissatisfaction of every unary predicate $U \in \{B, T_0, T_1, T_2, E\}$.

## Remarks

This corrects Lemma 5.2 of Bednarczyk and Kieroński, KR 2025 (Section 5, p. 97), proved in Appendix C.2 (Claims C.2 to C.6, pp. 16–19) of the extended version arXiv:2509.09218v1, an unrefereed preprint. In KR 2025 (Section 2, pp. 90–91), a semi-strong homomorphism is defined as an injective homomorphism preserving atomic $1$-types over the common signature $\sigma$ (which formally include diagonal atoms such as $P(x_1, x_1)$), while Claim C.4 (arXiv:2509.09218v1, pp. 16–18) establishes preservation of satisfaction and dissatisfaction of the unary predicates of $\sigma$; because $\varphi_{\mathbb S}$ imposes no irreflexivity condition on $P$, the page states preservation of the unary predicates $\{B, T_0, T_1, T_2, E\}$ as established by Claim C.4. In the even-descent case ($N$ even, $(N', M') = (N, M - 1)$, $0 < n < N$) of Claim C.6 (arXiv:2509.09218v1, p. 19), the printed appendix shifts the aligned row index to $M + 1$ instead of $M - 1$ and reverses the direction of the second induction.

## Depends on

- [Snake structures](snake-structures.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

- [The next point of a snake embedding has the right labels and edges](labels-and-edges-of-the-next-snake-point.md)
- [The next point of a snake embedding is new](the-next-snake-point-is-new.md)

## Expansion

No settled source proves the statement above. Its proof is derived here: the steps have pages, listed above, and the axioms (GH1), (GVO1) and (GVE1) give the next point. Bednarczyk and Kieroński, KR 2025 (Section 5, Lemma 5.2, p. 97), print the lemma for semi-strong homomorphisms (Section 2, pp. 90–91), and its only proof is Appendix C.2 (Claims C.2 to C.6, pp. 16–19) of the unrefereed preprint arXiv:2509.09218v1, which establishes preservation of the unary predicates only (Claim C.4), shifts the aligned row index in the even-descent case of Claim C.6, and leaves the last case of Claim C.6 ($N$ odd, $(N', M') = (N, M + 1)$, p. 19) to an analogy with the earlier cases. It remains to compare the statement and the proof with a settled source, for instance the authors' planned journal version.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 2, pp. 90–91; Section 5, Lemma 5.2, p. 97.
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards (Extended Version)", arXiv:2509.09218v1 (11 September 2025), <https://arxiv.org/abs/2509.09218v1>, an unrefereed preprint: Section 5, Lemma 5.2, p. 9; Appendix C.2, Claims C.2–C.6, pp. 16–19.
