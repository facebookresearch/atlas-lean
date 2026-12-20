# Semantic embedding of finite graphs gives undecidability

Let $\mathcal{L}$ be a finite first-order language with equality, let $K$ be a nonempty class of nonempty $\mathcal{L}$-structures, and let $\mathcal{G}_{\mathrm{fin}}$ be the class of all finite nonempty undirected [simple graphs](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) $(V, E)$ (where $E$ is symmetric and irreflexive). Suppose that for some $p \geq 0$ new constant symbols $c_1, \dots, c_p$ there is a [semantic embedding](uniform-interpretability-with-parameters.md)

$$
\mathcal{G}_{\mathrm{fin}} \xrightarrow{\mathrm{sem}} K(c_1, \dots, c_p)
$$

(of any dimension $n \geq 1$, with formulas $\Delta, \Phi_r, \mathrm{Eq}$). Then the first-order theory $\mathrm{Th}(K)$ is undecidable: under a Gödel numbering of $\mathcal{L}$-sentences computable in both directions, the set of codes of sentences in $\mathrm{Th}(K)$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Burris and Sankappanavar state this as Theorem 5.18(b) (p. 245, attributed to Ershov and Rabin), without proof, as the quotient form of Theorem 5.14 (p. 242), for which they refer to Ershov, Lavrov, Taimanov and Taitslin (1965) (not read; unverified) and Rabin (1965) (not read; unverified). The source leaves the finite-language assumption and Gödel numbering implicit; the page states them explicitly and reads decidability through multi-stack machines.

## Depends on

- [Semantic embedding and uniform interpretability with parameters](uniform-interpretability-with-parameters.md)
- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite graphs is hereditarily undecidable](sigma-2-theory-of-finite-graphs-is-hereditarily-undecidable.md)
- [Hereditary iff inseparable](../../hereditary-iff-inseparable.md)
- [Map](../../map.md)
- [Computable predicates are closed under conjunction](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/and.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer-Verlag, 1981; read in the authors' open-access Millennium Edition (2012 update) at <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf>: Chapter V, §5, Definition 5.13 and Theorem 5.14 (p. 242), Definition 5.17 and Theorem 5.18(b) (pp. 244–245).
- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 1, pp. 8 and 10–11; Section 3, Transfer Lemma 3.1, pp. 16–17; Section 4, Theorem 4.2, pp. 18–20.
- Yu. L. Ershov, I. A. Lavrov, A. D. Taimanov and M. A. Taitslin, "Elementary theories", *Russian Mathematical Surveys* 20(4):35–105, 1965 (not read; unverified).
- M. O. Rabin, "A simple method for undecidability proofs and some applications", in *Logic, Methodology and Philosophy of Science (1964)*, North-Holland, 1965, pp. 58–68 (not read; unverified).
