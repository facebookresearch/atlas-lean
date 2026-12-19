# Ruess–Shankar soundness, termination and completeness of Shostak congruence closure

Integrating a canonizer and algebraic solver for a Shostak theory $T$ with ground congruence closure yields a terminating, sound, and complete procedure `process` for deciding equality entailment $T_0 \vdash a = b$ from a finite set $T_0$ of $(\Sigma_U \cup \Sigma_T)$-equalities by comparing canonical forms.

Let $T$ be a $\Sigma_T$-theory equipped with a canonizer $\sigma$ and an algebraic solver $\mathrm{solve}$ satisfying the Ruess–Shankar canonizer and solver axioms (including idempotence, variable non-introduction, subterm canonicity, and solved-form output; Ruess–Shankar 2001, Section 3; 2002 TR, Chapter 2), and let $\Sigma_U$ be a disjoint signature of uninterpreted function symbols. Given a finite set $T_0$ of $(\Sigma_U \cup \Sigma_T)$-equalities, the Ruess–Shankar procedure $\mathrm{process}(T_0)$ (Ruess–Shankar 2001, Section 4; 2002 TR, Figure 3.1) starts from the empty solution set $S = \emptyset$ and iteratively processes each equality $c = d \in T_0$ via canonicalization $\mathrm{can}(S)$, subterm-reflexivity closure $S^+$, algebraic solving and composition (`merge`), and congruence closure (`cc`), returning either a functional solved-form substitution $S$ or $\bot$. An equality query $a = b$ (with $\mathrm{vars}(a = b) \subseteq \mathrm{vars}(T_0)$) is decided by checking whether $\mathrm{process}(T_0) = \bot$ or $\mathrm{can}(S)(a) \equiv \mathrm{can}(S)(b)$.

**Theorem (Ruess–Shankar, LICS Section 5 Theorem 5.8 and TR Chapter 4 Theorems 4.9 and 4.17).** For every theory $T$ satisfying the Ruess–Shankar canonizer and solver requirements and every finite set $T_0$ of $(\Sigma_U \cup \Sigma_T)$-equalities:

1. *Termination (LICS Section 5; TR Chapter 4):* $\mathrm{process}(T_0)$ terminates on every finite set $T_0$ of equalities, since each recursive congruence-closure merge strictly decreases the finite number of equivalence classes of uninterpreted terms in $\mathrm{dom}(S)$.
2. *Soundness (LICS Theorem 5.8; TR Theorem 4.9):* If $S = \mathrm{process}(T_0) \ne \bot$, $\mathrm{vars}(a = b) \subseteq \mathrm{vars}(T_0)$, and $\mathrm{can}(S)(a) \equiv \mathrm{can}(S)(b)$, then $T_0 \vdash a = b$ in $\mathrm{EUF} \cup T$; otherwise, if $\mathrm{process}(T_0) = \bot$, then $T_0 \vdash \mathit{false}$ (so $T_0$ is unsatisfiable in $\mathrm{EUF} \cup T$).
3. *Completeness (TR Theorem 4.17):* If $S = \mathrm{process}(T_0) \ne \bot$ and $T_0 \vdash a = b$ in $\mathrm{EUF} \cup T$, then $\mathrm{can}(S)(a) \equiv \mathrm{can}(S)(b)$.

This resolves the nontermination and incompleteness counterexamples to Shostak's original 1984 algorithm (Ruess–Shankar 2002 TR, Chapter 1). As noted by Barrett, Dill, and Stump (2002, Section 6.1) and Ganzinger (2002, Section 1 and Theorem 2), extending this equality-entailment procedure to decide arbitrary conjunctions of equalities and disequalities requires convexity of $T$ (testing each disequality $c \ne d$ by checking $\mathrm{can}(S)(c) \equiv \mathrm{can}(S)(d)$ when $S \ne \bot$).

## Depends on

- [Shostak theories: canonizers and algebraic solvers](shostak-canonizer-and-algebraic-solver.md)
- [Congruence closure by union-find](../../satisfiability-modulo-theories/congruence-closure-by-union-find.md)
- [Congruence closure on a term set](../../../../Logic/proof-theory/congruence-closure/cong-closure-on.md)

## Proof depends on

- [Shostak theories: canonizers and algebraic solvers](shostak-canonizer-and-algebraic-solver.md)
- [Congruence closure decides conjunctions of ground equalities](../../satisfiability-modulo-theories/congruence-closure-decides-conjunctions-of.md)

## Sources

- H. Ruess and N. Shankar, "Deconstructing Shostak", in *LICS 2001*, IEEE, 2001, pp. 19–28, [doi:10.1109/LICS.2001.932479](https://doi.org/10.1109/LICS.2001.932479), author's copy [https://www.csl.sri.com/papers/lics01/shostak2001.pdf](https://www.csl.sri.com/papers/lics01/shostak2001.pdf) (Sections 4–5 and Theorem 5.8: `process` algorithm, termination, soundness, and completeness for equality queries), expanded CSL Technical Report (2002) [https://www.csl.sri.com/people/shankar/shostakTR.pdf](https://www.csl.sri.com/people/shankar/shostakTR.pdf) (Chapter 1: counterexamples to Shostak 1984; Figure 3.1: `process`; Chapter 4, Theorems 4.9 and 4.17: soundness and completeness).
- C. W. Barrett, D. L. Dill, and A. Stump, "A generalization of Shostak's method for combining decision procedures", in *FroCoS 2002*, LNCS 2309, Springer, 2002, pp. 132–146, [doi:10.1007/3-540-45988-X_11](https://doi.org/10.1007/3-540-45988-X_11), author's copy [https://theory.stanford.edu/~barrett/pubs/BDS02-FROCOS02.pdf](https://theory.stanford.edu/~barrett/pubs/BDS02-FROCOS02.pdf) (Section 6.1: distinction between equality-query testing and full literal-conjunction satisfiability, requiring convexity).
- H. Ganzinger, "Shostak light", in *CADE-18*, LNAI 2392, Springer, 2002, pp. 332–346, [doi:10.1007/3-540-45620-1_28](https://doi.org/10.1007/3-540-45620-1_28) (Section 1 and Theorem 2: non-convexity obstruction for completeness with free function symbols).
