# Membership in a HyperLTL alternation level is Π¹₁-complete

For each fixed $n > 0$, deciding whether a HyperLTL sentence is equivalent to some sentence with at most $n$ alternating blocks of trace quantifiers starting with an existential block is $\Pi^1_1$-complete, as hard as HyperLTL unsatisfiability.

**Theorem (Fortin, Kuijer, Totzke and Zimmermann).** Fix a finite set $AP$ of atomic propositions. A [HyperLTL](../hyperltl.md) formula is a $\Sigma_0$- and $\Pi_0$-formula if it is quantifier-free; it is a $\Sigma_n$-formula if it has the form $\exists\pi_1 \cdots \exists\pi_k.\,\psi$ with $\psi$ a $\Pi_{n-1}$-formula, and a $\Pi_n$-formula if it has the form $\forall\pi_1 \cdots \forall\pi_k.\,\psi$ with $\psi$ a $\Sigma_{n-1}$-formula, where $k = 0$ is allowed. Two sentences are *equivalent* if they have the same models among all sets $T \subseteq (2^{AP})^\omega$. For every fixed $n > 0$, the problem asking whether a given HyperLTL sentence is equivalent to some $\Sigma_n$-sentence is $\Pi^1_1$-complete (Theorem 4.10 of the source), where $\Pi^1_1$ is the class of complements of $\Sigma^1_1$ sets of natural numbers, with $\Sigma^1_1$ the [analytical class $\Sigma^1_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md).

## Depends on

- [HyperLTL](../hyperltl.md)
- [HyperLTL satisfiability is Σ¹₁-complete](hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-sigma-1-1-completeness.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on


- [HyperLTL alternation-level membership lies in Π¹₁](hyperltl-alternation-upper-bound.md)
- [The translation from finite-word first-order logic to HyperLTL preserves truth](finite-word-to-hyperltl-translation.md)
- [Split trace sets for HyperLTL](split-hyperltl-trace-sets.md)
- [HyperLTL combines specifications on the two parts of a split trace set](hyperltl-composition-on-split-sets.md)

## Expansion

*Upper bound.* Test non-equivalence by satisfiability of the prenex form of the symmetric difference. Then quantify existentially over the effectively enumerable codes of $\Sigma_n$ sentences, using closure of $\Pi^1_1$ under existential number quantification. The upper-bound lemma records the resulting membership in $\Pi^1_1$; a general account of the analytical hierarchy should state the closure property separately.

*Strictness witness.* The forward translation of Lemma 4.4 is one ingredient of Theorem 4.2. The remaining argument uses strictness of the finite-word first-order hierarchy, the prefix-preserving translation back on stretched encodings, and the restriction to finite trace sets whose traces are eventually empty. The hardness proof for $n>1$ also needs the version of this witness whose traces all switch to the marker at a common time.

*Lower bound for $n>1$.* Reduce HyperLTL unsatisfiability, the $\Pi^1_1$-complete complement of satisfiability. Lemma 4.12 combines the witness and the input sentence on split sets, but does not by itself exclude nonsplit models. The reduction still needs the split-model restriction, the boundedness test of Lemma 4.11, and the level-preserving decomposition of Lemma 4.13. Check both directions: an unsatisfiable input gives an unsatisfiable output, which has a $\Sigma_n$ representative; for a satisfiable input, fixing a right-hand model in the decomposition would turn any $\Sigma_n$ representative of the output into one for the strictness witness.

*Lower bound for $n=1$.* This case uses a separate construction. It needs the finite-model property for satisfiable $\Sigma_1$ sentences and a construction that forces traces carrying a fresh marker exactly once, with one such trace for each possible marker position, while testing the input on the unmarked traces. This makes the output unsatisfiable exactly when the input is, and otherwise excludes a $\Sigma_1$ representative because every output model is infinite.

*Analytical hierarchy.* A general definition should state the levels $\Sigma^1_j$ and $\Pi^1_j$ by alternating blocks of type-1 quantifiers and define completeness under computable many-one reductions. Section 2.3 and the introduction to Section 4 describe the first analytical level and its dual, not the full family.

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", *Logical Methods in Computer Science* 21(1), 2025, article 3, <https://doi.org/10.46298/lmcs-21(1:3)2025>; numbers from arXiv:2303.16699v5, <https://arxiv.org/abs/2303.16699v5>: Section 4.1 (the quantifier alternation hierarchy), Theorem 4.2, and Theorem 4.10 with its proof (Lemmas 4.11 to 4.13).
