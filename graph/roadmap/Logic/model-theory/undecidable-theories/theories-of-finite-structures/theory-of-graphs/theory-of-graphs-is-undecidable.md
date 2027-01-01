# The theory of graphs is undecidable

Let $\mathcal{G}$ be the class of all nonempty [undirected graphs](first-order-theory-of-graphs.md), and let $\mathrm{Th}(\mathcal{G})$ be its [first-order theory](first-order-theory-of-graphs.md) in the language $\{E\}$ with equality. Then $\mathrm{Th}(\mathcal{G})$ is undecidable: the set of codes of sentences in $\mathrm{Th}(\mathcal{G})$ is not [decidable](../../decides-sentence-set.md) by a [multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) with respect to a fixed finite-alphabet sentence coding.

## Remarks

The source's claims beyond the statement above. Willard states that $\mathrm{Th}(\mathcal{G})$ is undecidable, citing H. Rogers, *Certain logical reduction and decision problems*, *Annals of Mathematics* 64(2):264–284, 1956 (not read; unverified) (Willard, Section 1, p. 2). Tyrrell states that the theory of nontrivial (nonempty) graphs is undecidable, citing M. D. Fried and M. Jarden, *Field Arithmetic*, Corollary 28.5.3 (not read; unverified), Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, *Elementary theories*, *Russian Mathematical Surveys* 20(4):35–105, 1965, Theorem 3.3.3 (not read; unverified), and A. Church and W. V. Quine, *Some theorems on definability and decidability*, *Journal of Symbolic Logic* 17:179–187, 1952, Theorem III (not read; unverified) for the undecidability of the theory of a binary symmetric predicate (Tyrrell 2023, Appendix A.2, p. 112; 2023 preprint, p. 4). Nies observes that because a syntactic fragment $S$ is decidable, undecidability of a fragment $T \cap S$ implies undecidability of the whole theory $T$ (Nies, Section 1, p. 8).

## Depends on

- [The first-order theory of graphs](first-order-theory-of-graphs.md)
- [Decides Sentence Set](../../decides-sentence-set.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite graphs is hereditarily undecidable](../theory-of-all-finite-graphs/sigma-2-theory-of-finite-graphs-is-hereditarily-undecidable.md)

## Sources

- R. Willard, "Hereditary undecidability of some theories of finite structures", author's open-access copy (13 pp.) at <https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf>: Section 1, p. 2; published in *Journal of Symbolic Logic* 59(4):1254–1262, 1994, doi:10.2307/2275703 (not read; unverified).
- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.2, p. 112.
- B. Tyrrell, "Finite Undecidability in Fields II: PAC, PRC & PpC Fields", [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2) (9 June 2023): Section 2, proof of Corollary 2.8, p. 4; published as *Finite undecidability in PAC and PRC fields*, *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465 (not read; unverified).
- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 1, pp. 8, 10, and Section 4, Theorem 4.2, pp. 18–20.
- H. Rogers, "Certain logical reduction and decision problems", *Annals of Mathematics* 64(2):264–284, 1956, doi:10.2307/1969974 (not read; unverified), cited through Willard, Section 1, p. 2.
