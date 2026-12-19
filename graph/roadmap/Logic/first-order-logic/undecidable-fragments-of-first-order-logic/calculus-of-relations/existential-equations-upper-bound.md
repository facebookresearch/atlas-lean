# The equational theory of the existential calculus with closure is in Π⁰₁

Given two [existential relation terms](positive-and-existential-relation-terms.md) $t,s$ in $\mathrm{ECoR}^*$, consider whether they denote the same relation under every interpretation on every nonempty carrier. The set of valid equations $t=s$ is in $\Pi^0_1$. This upper bound allows converse on compound terms as well as on letters and their complements.

## Depends on

- [Positive and existential relation terms with closure](positive-and-existential-relation-terms.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [The hierarchy is closed under computable precomposition](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/comp-closure.md)
- [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md)
- [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)

## Expansion

For [co-recognizability](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md), separate the reduction to converse normal form from the search for a failed inclusion, in either direction. For the latter, link the graph characterization by edge saturations (Theorem 18), the resulting family of finite countermodels with two distinguished vertices (Lemma 21), and evaluation at a pair of vertices in a finite model (Proposition 20). The proof of Lemma 22 uses enumerability of the candidate structures, not a uniform bound on their size.

## Sources

- Y. Nakamura, *Existential Calculi of Relations with Transitive Closure: Complexity and Edge Saturations*, LICS 2023, [arXiv:2304.12079v1](https://arxiv.org/abs/2304.12079v1), Section III-A, footnote 4 (scope of the upper bounds), Sections IV-B–C, Theorem 18, Proposition 20 and Lemmas 21–22 (pp. 5–6).
