# The superintuitionistic predicate logic of ω is not recursively enumerable

The intuitionistic predicate logic of the single Kripke frame $(\mathbb{N}, \leq)$, with expanding or constant domains, is both $\Sigma^0_1$-hard and $\Pi^0_1$-hard, hence neither recursively enumerable nor co-recursively enumerable, already with two individual variables, one binary and unary predicate letters, and for positive formulas.

**Setting.** Formulas are intuitionistic predicate formulas, without equality, constants or function symbols, evaluated in Kripke models as for [quantified intuitionistic logic](quantified-intuitionistic-logic-qint.md). Let $\mathfrak{G} = (\mathbb{N}, \leq)$. $\mathbf{QSIL}^{e}\mathfrak{G}$ is the set of formulas valid in all models over $\mathfrak{G}$ with expanding domains, and $\mathbf{QSIL}(\mathfrak{G} \odot \mathbb{N})$ the set of formulas valid in all models over $\mathfrak{G}$ with the constant domain $\mathbb{N}$. For a logic $L$, $L^+$ is its positive fragment (formulas without $\bot$).

**Theorem (Rybakov).** Restrict the language to two individual variables, a single binary predicate letter and infinitely many unary predicate letters. Then every logic $L$ with

$$
\mathbf{QSIL}^{e}\mathfrak{G} \subseteq L \subseteq \mathbf{QSIL}(\mathfrak{G} \odot \mathbb{N})
$$

is both $\Sigma^0_1$-hard and $\Pi^0_1$-hard (Theorem 7.3), and so is its positive fragment $L^+$ (Theorem 8.8). In particular the logics of $\omega$ with expanding domains and with constant domains are not recursively enumerable.

## Depends on

- [Quantified intuitionistic logic QInt](quantified-intuitionistic-logic-qint.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Superintuitionistic predicate logics between QLC and the logic of ⟨ℕ, ≤⟩ with constant domain ℕ are Σ⁰₁-hard with two variables, one binary letter and unary letters](two-variable-qlc/logics-between-qlc-and-omega-are-sigma-1-hard.md)
- [Positive fragments of superintuitionistic predicate logics between QLC and the logic of ⟨ℕ, ≤⟩ with constant domain ℕ are Σ⁰₁-hard with two variables, one binary letter and unary letters](two-variable-qlc/positive-logics-between-qlc-and-omega-are-hard.md)
- [Tiling with an eventually constant left column is $\Sigma^0_1$-hard](tiling-with-an-eventually-constant-left-column-is-sigma-0-1-hard.md)
- [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Expansion

- Prove that there is an algorithm assigning to each [finite set](../../../../SetTheory/finite-sets/finite-set.md) $T = \{t_0, t_1, \dots, t_n\}$ of tile types, $n \ge 1$, a formula $\psi_T$ with two individual variables, a single binary predicate letter and unary predicate letters such that, for every logic $L$ with $\mathbf{QSIL}^{e}\mathfrak{G} \subseteq L \subseteq \mathbf{QSIL}(\mathfrak{G} \odot \mathbb{N})$, $\psi_T \notin L$ if and only if there is a $T$-tiling satisfying (T1) to (T4) in the sense of [Tiling with a fixed origin and an eventually constant left column](tiling-with-a-fixed-origin-and-an-eventually-constant-left-column.md) (Rybakov, 2025, arXiv:2505.00531v2, Section 7).
- Prove that there is an algorithm assigning to each finite set $T = \{t_0, t_1, \dots, t_n\}$ of tile types, $n \ge 1$, a positive formula $\psi^+_T$ with two individual variables, a single binary predicate letter and unary predicate letters such that, for every logic $L$ with $\mathbf{QSIL}^{e}\mathfrak{G} \subseteq L \subseteq \mathbf{QSIL}(\mathfrak{G} \odot \mathbb{N})$, $\psi^+_T \notin L$ if and only if there is a $T$-tiling satisfying (T1) to (T4) (Rybakov, 2025, arXiv:2505.00531v2, Section 8).
- Prove that every infinite subset of $\mathbb{N}$ is cofinal in $\langle \mathbb{N}, \leq \rangle$, that is, has elements above every natural number (used without proof in Rybakov, 2025, arXiv:2505.00531v2, proof of Lemma 7.2).

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, doi:10.1016/j.apal.2026.103811; read as arXiv:2505.00531v2, <https://arxiv.org/abs/2505.00531v2>: Section 2, Theorems 6.2, 7.3 and 8.8, Section 7 and the appendix (Section 10) of arXiv:2505.00531v2.
- arXiv:2505.00531v2 (2025), read; published as M. Rybakov, *Annals of Pure and Applied Logic* 177(10), 2026, article 103811.
