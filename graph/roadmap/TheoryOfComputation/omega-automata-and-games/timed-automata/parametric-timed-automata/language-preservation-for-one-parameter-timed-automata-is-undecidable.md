# Language preservation for one-parameter timed automata is undecidable

No algorithm decides, given a parametric timed automaton with one parameter and a reference valuation, whether some other
valuation yields the same untimed language.

Let $\mathcal{A}$ be a parametric timed automaton in the syntax of the source (see
[parametric timed automata](parametric-timed-automata.md): atomic constraints $x \bowtie p + c$, $x \bowtie c$ and
$p \bowtie c$ with ${\bowtie} \in \{<, \le, =, \ge, >\}$ and $c \in \mathbb{Z}$; parameter valuations in $\mathbb{Q}_{\ge 0}$).
For a valuation $v$, the *untimed language* $\mathcal{L}(v(\mathcal{A}))$ is the set of (finite or infinite) action
sequences of the maximal runs of $v(\mathcal{A})$, and the set of *untimed traces* $\mathrm{Traces}(v(\mathcal{A}))$ is the
set of their sequences of pairs (location, action).

The *language preservation problem* asks, given $\mathcal{A}$ and a parameter valuation $v$, whether there is a valuation
$v' \neq v$ with $\mathcal{L}(v'(\mathcal{A})) = \mathcal{L}(v(\mathcal{A}))$.

**Theorem.** The language preservation problem for PTAs with one parameter is undecidable, both over discrete and over
continuous time, and both for integer and for rational parameter valuations.

## Remarks

The source's claims beyond the statement above.

- Proposition 3.4: “Given a PTA A and a parameter valuation v, the existence of a valuation v′ ≠ v such that the language of v′(A) is a strict subset of that of v(A) is undecidable (similarly for non-strict subset, and for strict and non-strict superset).”
- Proposition 3.5: “Given a PTA A and a parameter valuation v, the problems of the existence of a valuation v′ ≠ v such that the set of non-necessarily maximal finite untimed words of v′(A) is equal to, strictly included in, included in or equal to, larger than or equal to, or strictly larger than that of v(A), respectively, are undecidable.”
- Definition 5.1: “An extended 1-clock PTA (1cPTA for short) is a PTA with only one clock and possibly several parameters, and allowing guards and invariants of the form x ⋈ Σᵢ αᵢ pᵢ + c, with pᵢ ∈ P and αᵢ, c ∈ ℤ.” Theorem 5.7: “Let A be a deterministic 1cPTA and v be a parameter valuation. The set of parameters for which the language is the same as in v(A) is computable […]”.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- É. André, D. Lime, N. Markey, "Language preservation problems in parametric timed automata", *Logical Methods in Computer Science* 16(1), article 5, 2020, doi:[10.23638/LMCS-16(1:5)2020](https://doi.org/10.23638/LMCS-16(1:5)2020). Numbering of the version read, arXiv:1807.07091v3: Theorem 3.1 (language preservation), Lemma 3.2 (the reduction to EF-emptiness), Propositions 3.4 and 3.5 (inclusion variants), Definition 2.7 (the problems), and Definition 5.1 and Theorem 5.7 (extended one-clock PTAs).
