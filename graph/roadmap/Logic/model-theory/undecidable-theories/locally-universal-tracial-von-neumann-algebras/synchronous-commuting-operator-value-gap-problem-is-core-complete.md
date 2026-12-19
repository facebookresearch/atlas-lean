# Synchronous commuting-operator value gap problem is coRE-complete

**Theorem (Lin).** There is a computable map taking each Turing machine description $M$ to a synchronous nonlocal game $\mathfrak{G}_M = (Q_M, A_M, \mu_M, D_M)$ with finite nonempty question and answer sets and rational question probabilities $\mu_M$ such that:

- if $M$ does not halt, then $\omega_{\mathrm{co}}^s(\mathfrak{G}_M) = 1$;
- if $M$ halts, then $\omega_{\mathrm{co}}^s(\mathfrak{G}_M) \le \frac{1}{2}$.

Equivalently, the promise problem $\mathrm{MIP}_s^{\mathrm{co}}$ of deciding, for a synchronous nonlocal game promised to have synchronous commuting-operator value $1$ or at most $\frac{1}{2}$, which case holds is $\mathrm{coRE}$-complete.

## Depends on

- [Synchronous nonlocal games and synchronous commuting-operator value](synchronous-nonlocal-games-and-commuting-operator-value.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Informally uses

- [The NPA semidefinite hierarchy converges to the commuting-operator value](../../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/npa-hierarchy-converges-to-commuting-operator-value.md)
- [Deciding whether the commuting-operator value of a nonlocal game is 1 or at most 1/2 is coRE-complete](../../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/commuting-operator-value-gap-problem-is-core-complete.md)

## Expansion

Lin proves $\mathrm{MIP}^{\mathrm{co}} = \mathrm{coRE}$ through the synchronous subclass $k\text{-}\mathrm{CLMIP}^{\mathrm{co}}$ of synchronous $k$-th level conditionally linear (CL) samplable games ($k \ge 7$; Sections 6.2-6.3.1, pp. 58-62 of arXiv:2510.07162v1) and states directly in Section 1 (p. 4) that, because the proof uses the synchronous game framework, $\mathrm{MIP}_s^{\mathrm{co}}$ is also $\mathrm{coRE}$-complete (Arulseelan and Manzoor, Fact 3.2, pp. 4-5 of arXiv:2508.21709v2).

For membership in $\mathrm{coRE}$ of the unrestricted commuting-operator value problem, Lin uses the NPA semidefinite hierarchy (Lemma 6.8 and Theorem 6.9, p. 61; this yields upper bounds converging to the unrestricted value $\omega_{\mathrm{co}}(\mathfrak{G})$, which need not equal $\omega_{\mathrm{co}}^s(\mathfrak{G})$ on an arbitrary synchronous game).

For hardness, Lin establishes a gap-compression theorem for synchronous CL verifiers (`Gapcompress`, Theorem 6.5 and Corollary 6.6, pp. 59-60; proof in Section 6.4, pp. 65-69, via question reduction by introspection, answer reduction, and an information-theoretic anchored parallel repetition theorem in the commuting-operator model) whose completeness clause preserves the existence of a perfect oracularizable strategy (the proof on p. 69 notes that for a synchronous game sequence any perfect strategy is synchronous, while Lemma 8.1, pp. 88-89, and Lemma 9.2, p. 106, construct synchronous strategies for the oracularization and anchoring steps), combined with the weak compressibility criterion (Theorem 4.5, pp. 40-42) and Pseudocode 6 (p. 62). Lin also states Theorem 3.13 (p. 36, crediting Mousavi, Nezhadi, and Yuen 2022, Theorem 3.2 (not read; unverified)) that $\omega^t(\mathcal{G}) = 1 \implies \omega_s^t(\mathcal{G}) = 1$ for synchronous games satisfying $\mu(x, x) > 0$ for all $x \in Q$ and $D(x, x, a, b) = \delta_{a, b}$. A good expansion separates synchronous membership from the unrestricted NPA hierarchy and links the weak compressibility criterion, synchronous CL verifiers, the commuting-operator gap-compression theorem, and Theorem 3.13.

## Sources

- J. Lin, "MIPco=coRE", *Proceedings of the 58th Annual ACM Symposium on Theory of Computing (STOC 2026)*, pp. 314-322, 2026, doi:10.1145/3798129.3800751 (not read; unverified); read as arXiv:2510.07162v1, <https://arxiv.org/abs/2510.07162v1>: Section 1 (Theorem 1.1 and synchronous remark, p. 4), Section 3.5 (Theorem 3.13, p. 36), Section 4 (Theorem 4.5, pp. 40-42), Sections 6.2-6.4 (Definition 6.4, Theorem 6.5, Corollary 6.6, Definition 6.7, Lemma 6.8, Theorem 6.9, Corollary 6.10, Pseudocode 6, and proof of Theorem 6.5, pp. 58-62 and 65-69), Section 8.1 (Lemma 8.1, pp. 88-89), and Section 9 (Definition 9.1 and Lemma 9.2, p. 106).
- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 3.1, Fact 3.2, pp. 4-5.
