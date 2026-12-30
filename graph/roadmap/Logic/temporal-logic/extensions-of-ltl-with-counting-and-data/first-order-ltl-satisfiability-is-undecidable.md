# Satisfiability of first-order LTL over action traces is undecidable

**Theorem (Bauer, Küster and Vegliach).** Satisfiability of [first-order LTL over action traces](first-order-ltl-over-action-traces.md) is undecidable: no algorithm decides, given a sorted signature $\Gamma$ and a sentence $\psi$ of $\mathrm{LTL}^{\mathrm{FO}}_\Gamma$, whether $\psi$ is satisfiable.

## Remarks

The source's claims beyond the statement above.

The source also shows that the prefix problem for $\mathrm{LTL}^{\mathrm{FO}}$, whether every infinite first-order temporal structure that begins with a given finite one satisfies a given sentence (or whether every one violates it), is undecidable (Theorem 5, proved through Lemma 2), and it gives a sound but incomplete monitoring procedure based on spawning automata (Section 5).

## Depends on

- [First-order LTL over action traces](first-order-ltl-over-action-traces.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite satisfiability of first-order sentences reduces to satisfiability of first-order LTL](finite-satisfiability-reduces-to-first-order-ltl.md) (Lemma 1 of the source)
- [Satisfiability of relational calculus queries is undecidable](../../../ComputerScience/databases/query-language-expressiveness/satisfiability-of-relational-calculus-queries-is-undecidable.md) (Trakhtenbrot's theorem, in its database form; the source cites it from L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, §9)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Bauer, J.-C. Küster and G. Vegliach, *From propositional to first-order monitoring*, in *Runtime Verification*, Lecture Notes in Computer Science, Springer, 2013, pp. 59–75, doi:[10.1007/978-3-642-40787-1_4](https://doi.org/10.1007/978-3-642-40787-1_4); read as arXiv:1303.3645v1, <https://arxiv.org/abs/1303.3645v1>, whose numbering is used: Theorem 2 and its proof idea in Section 4, p. 7; Lemma 2 and Theorem 5 in Section 4, p. 8; and Section 5, pp. 8–13.
