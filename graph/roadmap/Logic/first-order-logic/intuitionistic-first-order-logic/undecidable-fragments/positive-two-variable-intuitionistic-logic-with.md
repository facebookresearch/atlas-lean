# Positive two-variable intuitionistic logic with one monadic letter is undecidable

There is no algorithm that decides which positive first-order formulas with two individual variables and a single monadic predicate letter, without constants, function symbols or equality, are theorems of intuitionistic predicate logic.

**Theorem (Rybakov and Shkatov).** The positive fragment of [$\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md) in the language with two individual variables and a single predicate letter, which is monadic, is undecidable: no algorithm decides, for $\bot$-free formulas built from one unary letter $P$, the variables $x, y$, the constant $\top$, the connectives $\wedge$, $\vee$, $\to$ and the quantifiers $\exists$, $\forall$, whether they belong to $\mathbf{QInt}$.

Remark 3.10 of the source states that the results of its Section 3 also hold for Kripke frames with constant domains. The same conclusion holds for every logic in the interval $[\mathbf{QBL}, \mathbf{QKC}]$ (Theorem 3.8 of the source; all logics between $\mathbf{QInt}$ and $\mathbf{QKC}$ share their positive fragment) and, by a modification of the construction, for every logic in $[\mathbf{QBL}, \mathbf{QFL}]$ (Theorem 3.9), where $\mathbf{QKC}$ is the logic of the weak law of excluded middle and $\mathbf{QBL}$ and $\mathbf{QFL}$ are the first-order counterparts of Visser's basic and formal logics.

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](quantified-intuitionistic-logic-qint.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [The positive monadic two-variable fragment of intuitionistic predicate logic is undecidable](positive-monadic-two-variable-intuitionistic-logic-is-undecidable.md)
- [Positive monadic intuitionistic formulas embed into formulas with one monadic letter](positive-monadic-intuitionistic-formulas-embed-into-one-monadic-letter.md)

## Expansion

- Prove that for every positive formula $\varphi$ whose predicate letters are monadic, the translation $\varphi^*$ of the embedding into one monadic letter introduces no new individual variables (stated without proof in Rybakov and Shkatov, 2019, Section 3.2).

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:10.1007/s11225-018-9815-7; read as arXiv:1706.05060v5, <https://arxiv.org/abs/1706.05060v5>: Theorem 3.7 of arXiv:1706.05060v5 (with Theorem 3.4 and Remark 3.10). Correction: *Studia Logica* 110(2):597–598, doi:10.1007/s11225-021-09977-8.
