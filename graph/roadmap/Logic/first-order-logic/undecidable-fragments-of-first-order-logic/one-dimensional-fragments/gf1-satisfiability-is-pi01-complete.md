# Satisfiability of the general one-dimensional fragment is Π⁰₁-complete

The satisfiability problem of the general one-dimensional fragment of first-order logic is $\Pi^0_1$-complete under many-one reductions.

**Theorem (Hella and Kuusisto).** The [satisfiability problem](satisfiability-problem-of-gf1.md) $\mathrm{Sat}(\mathrm{GF}_1) \subseteq \mathbb N$ of the [general one-dimensional fragment](general-one-dimensional-fragment.md) $\mathrm{GF}_1$, the set of codes of the sentences of $\mathrm{GF}_1$ over the vocabulary $\mathcal T$ that are true in some structure with a nonempty domain, is $\Pi^0_1$-complete under many-one reductions:

1. $\mathrm{Sat}(\mathrm{GF}_1)$ is in the [arithmetical class $\Pi_1$](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md);
2. for every predicate $P$ on $\mathbb N$ in $\Pi_1$ there is a computable function $f : \mathbb N \to \mathbb N$ such that, for every $n \in \mathbb N$, $P(n)$ holds if and only if $f(n) \in \mathrm{Sat}(\mathrm{GF}_1)$.

## Remarks

The source's proof of Proposition C.1 ends by concluding $\Pi^0_1$-hardness from the reduction, and membership in $\Pi^0_1$ from the fact that $\mathrm{GF}_1$ is a fragment of first-order logic (Appendix C, p. 291). Just before the proposition the source calls the tiling problem for $\mathbb N \times \mathbb N$ well known to be undecidable, indeed $\Pi^0_1$-complete, and says that the proposition follows easily from it (p. 290). Section 5 says that both extensions of $\mathrm{UF}_1$ it considers are $\Pi^0_1$-complete and leaves the proofs to the appendix (p. 287). The source names no kind of reduction; the page adds that the reductions are many-one reductions.

The source's claims beyond the statement above. Of the natural ways to generalize $\mathrm{UF}_1$ to a two-dimensional logic, the source studies one, the *strongly uniform two-dimensional fragment* $\mathrm{SUF}_2$ of first-order logic (Section 5, p. 287), and its Theorem C.3 states that the satisfiability problem of $\mathrm{SUF}_2$ is $\Pi^0_1$-complete (Appendix C, p. 291).

## Depends on

- [The satisfiability problem of the general one-dimensional fragment](satisfiability-problem-of-gf1.md)
- [General one-dimensional fragment of first-order logic](general-one-dimensional-fragment.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The ℕ × ℕ tiling problem reduces to satisfiability of GF₁](tiling-reduces-to-gf1-satisfiability.md)

## Expansion

The source's proof has three steps that no page states, and this page becomes ready once each has a page.

- *The ℕ × ℕ tiling problem is $\Pi^0_1$-hard* (proof prerequisite): every predicate in $\Pi_1$ many-one reduces to [the ℕ × ℕ tiling problem](grid-tiling-problem.md). The source cites no proof. With it, the reduction above and the transitivity step below give item 2. Leads: [The emptiness index set is Π⁰₁-complete](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md), which with transitivity leaves one reduction, from that set to the tiling problem; E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, in the authors' copy: §3.1.1, p. 88 (domino problems are complete for the co-r.e. sets), Proposition 3.1.3, p. 89 (tilings of $\mathbb Z \times \mathbb Z$ and of $\mathbb N \times \mathbb N$), and Theorem 3.1.7, p. 90, with its proof in Appendix A; R. Berger, *The undecidability of the domino problem*, *Memoirs of the American Mathematical Society* 66, 1966. The pages [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md), [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md) and [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md) give undecidability only.
- *Many-one reducibility is transitive* (proof prerequisite): Mathlib states it as `ManyOneReducible.trans`; the page that credits it belongs under `## Proof depends on`.
- *Satisfiability of first-order sentences over $\mathcal T$ is in $\Pi_1$* (proof prerequisite): the set of codes of first-order sentences over a countable relational vocabulary such as $\mathcal T$ that are true in no structure is recursively enumerable, which with the decidable syntax of $\mathrm{GF}_1$ gives item 1, as the source infers (p. 291). Leads: the completeness theorem, [Soundness and completeness of first-order natural deduction](../../g-del-s-completeness-theorem/provable-iff-models.md); [Re logical Validity Codes](../../../model-theory/undecidable-theories/re-logical-validity-codes.md), which states recursive enumerability for a finite language with equality; [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md) and [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md); [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md); and Börger, Grädel and Gurevich, authors' copy, p. 240 ($\mathrm{Sat}(X)$ is co-r.e. for every recursive set $X$ of first-order formulae).

## Sources

- L. Hella and A. Kuusisto, "One-dimensional Fragment of First-order Logic", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic 10 (AiML 2014)*, College Publications, 2014, pp. 274–293; read in the [copy on the conference's website](http://www.aiml.net/volumes/volume10/Hella-Kuusisto.pdf), whose page numbers are given, and checked against arXiv:1404.4004v1 (<https://arxiv.org/abs/1404.4004v1>), its only version, which numbers the sections and results alike: Section 5, p. 287, and Appendix C, pp. 290–291 (Proposition C.1 and its proof, and Theorem C.3).
